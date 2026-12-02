// chiaki-tizen: bridge between chiaki-ng's core library and the Tizen web
// app's JavaScript. Exposes a small C ABI (ct_*) that JS calls via
// Module.ccall, and pushes events back to JS as JSON through
// window.ChiakiTizen._onEvent().
//
// Threading model:
//   - The module is linked with -s PROXY_TO_PTHREAD, so main() and every
//     ct_* entry point run off the browser main thread (a requirement of
//     the Tizen Sockets Extension).
//   - chiaki spawns its own pthreads for session/ctrl/takion/discovery.
//   - Events cross back to the JS main thread via MAIN_THREAD_EM_ASM
//     (synchronous — see the comment in EmitJson() for why the async
//     variant silently corrupted every event this bridge sends).

#include <chiaki/session.h>
#include <chiaki/discoveryservice.h>
#include <chiaki/regist.h>
#include <chiaki/opusdecoder.h>
#include <chiaki/base64.h>
#include <chiaki/log.h>

#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cerrno>
#include <atomic>
#include <string>
#include <memory>
#include <functional>
#include <thread>
#include <cstdarg>
#include <mutex>
#include <deque>
#include <algorithm>
#include <condition_variable>
#include <vector>
#include <chrono>

#include <sys/socket.h>
#include <sys/select.h>
#include <netinet/in.h>
#include <arpa/inet.h>
#include <unistd.h>
#include <mbedtls/base64.h>

#include "emss_player.hh"
#include "holepunch_bridge.h"
// PSN over-the-internet transport (promoted from the verified spikes)
#include "net/ws_client.h"
#include "net/stun.h"
#include "net/punch.h"

#ifdef __EMSCRIPTEN__
#include <emscripten.h>
#include <emscripten/threading.h>
#define CT_EXPORT extern "C" EMSCRIPTEN_KEEPALIVE
// TEMPORARY: routes a checkpoint string into the same on-screen HUD trail
// driven by window.__ctReport in index.html. ct_init() runs on a proxied
// pthread worker, where `window`/`__ctReport` don't exist (worker global
// scope is `self`), so this has to cross back to the main thread the same
// way EmitJson() below already does. Remove once the "unreachable" crash
// inside ct_init()'s call chain is diagnosed.
extern "C" void ct_post_to_js(int kind, const char *s);
#define CT_CHECKPOINT(msg) ct_post_to_js(2, (msg))
// TEMPORARY: every ct_* entry point except ct_init() is called directly via
// Module.cwrap from JS UI handlers (button presses, etc.), i.e. on the real
// browser main thread — not the pthread worker main()/ct_init() run on.
// Confirmed for real: Samsung's Tizen Sockets Extension explicitly throws
// "Cannot call host binding function from JS" when chiaki_regist_start()
// (reached from ct_regist_start(), called this way) tries to open a socket.
//
// First attempt used emscripten_sync_run_in_main_runtime_thread_(), which
// turned out to be a no-op here: per its own doc comment, "if this thread
// is the main thread, the operation is immediately performed" — and we ARE
// already on the main thread when calling it from ct_regist_start(), so it
// just ran inline, same broken thread as before.
//
// What we actually need is emscripten_async_queue_on_thread_(), which can
// target an arbitrary specific pthread_t (g_worker_thread) rather than "the
// main thread". It's async-only, and that's a hard requirement, not just
// an inconvenience: the browser main thread can never synchronously block
// waiting on a worker (same restriction that made blocking calls dangerous
// everywhere else in this investigation) — it has to stay free to receive
// the worker's response. So every dispatched trampoline must report its
// result back via EmitEvent (safe now that EmitJson is synchronous the
// other direction) instead of returning a value to the caller.
//
// argsPtr must be heap-allocated by the caller (not stack/local) — this
// call returns before the worker ever runs the trampoline, so anything
// stack-scoped at the call site would be long gone by then. The trampoline
// is responsible for freeing it once done.
#define CT_DISPATCH_TO_WORKER(trampoline, argsPtr) \
	emscripten_async_queue_on_thread(g_worker_thread, EM_FUNC_SIG_VI, (trampoline), nullptr, (void *)(argsPtr))
#else
// Native syntax-check build: EM_ASM becomes a no-op.
#define CT_EXPORT extern "C"
#define MAIN_THREAD_ASYNC_EM_ASM(code, ...) do {} while(0)
#define MAIN_THREAD_EM_ASM(code, ...) do {} while(0)
#define CT_CHECKPOINT(msg) do {} while(0)
#define CT_DISPATCH_TO_WORKER(trampoline, argsPtr) (trampoline)((void *)(argsPtr))
#endif

// ---------------------------------------------------------------------------
// Native -> UI hand-off. ALWAYS asynchronous, with a heap copy that the UI
// frees. The UI side (window.__ctDeferNative in index.html) does not run the
// handler immediately: it queues it and runs it from a microtask, i.e. after
// Emscripten's proxied-call processing has returned. Running app JS (which
// calls back into wasm and may wait on locks) inside that processing, where
// Emscripten refuses to process further proxied calls, is what deadlocked
// against the Tizen socket layer's synchronous socket create/close calls.
// kind: 0 = event JSON, 1 = log line, 2 = ct_init checkpoint.
// ---------------------------------------------------------------------------
extern "C" void ct_post_to_js(int kind, const char *s)
{
#ifdef __EMSCRIPTEN__
	if(!s)
		return;
	char *heap = strdup(s);
	if(!heap)
		return;
	MAIN_THREAD_ASYNC_EM_ASM({
		var s = UTF8ToString($0);
		var p = $0;
		var f = _free;
		if (typeof window !== 'undefined' && window.__ctDeferNative)
			window.__ctDeferNative($1, s, function() { f(p); });
		else
			f(p);
	}, heap, kind);
#else
	std::fprintf(stderr, "%s\n", s);
#endif
}

extern "C" void ct_async_logf(const char *fmt, ...)
{
	char buf[600];
	va_list ap;
	va_start(ap, fmt);
	vsnprintf(buf, sizeof(buf), fmt, ap);
	va_end(ap);
	size_t n = std::strlen(buf);
	while(n && (buf[n - 1] == '\n' || buf[n - 1] == '\r'))
		buf[--n] = 0;
	ct_post_to_js(1, buf);
}

namespace
{

// ---------------------------------------------------------------------------
// Event channel to JS
// ---------------------------------------------------------------------------

namespace rlog {
extern std::atomic<bool> enabled;
void Push(const char *src, const std::string &line);
}

// Short event name from {"type":"xyz",...} for the network debug log.
static std::string EventTypeOf(const std::string &json)
{
	size_t a = json.find("\"type\":\"");
	if(a == std::string::npos)
		return "?";
	a += 8;
	size_t b = json.find('"', a);
	return json.substr(a, b == std::string::npos ? 32 : std::min<size_t>(b - a, 32));
}

void EmitJson(const std::string &json)
{
	// Log the hand-off to the UI thread and its return: if the UI thread is
	// frozen, the last "-> JS" without a matching "<- JS" shows where.
	std::string ev_type;
	bool trace = true;
	if(trace)
	{
		ev_type = EventTypeOf(json);
		if(ev_type == "streamStats" || ev_type == "log")
			trace = false;
		else
			rlog::Push("emit", "-> JS " + ev_type);
	}
#ifdef __EMSCRIPTEN__
	// Was MAIN_THREAD_ASYNC_EM_ASM, which queues the JS callback and returns
	// immediately without waiting for the main thread to run it. json.c_str()
	// points into this function's own stack frame (small strings like
	// {"type":"ready"} live inline via SSO), which becomes invalid the
	// instant EmitJson() returns — i.e. before the main thread ever gets to
	// it. By the time UTF8ToString($0) actually runs, it's reading
	// stack memory that's very likely already been overwritten by whatever
	// the caller did next (e.g. the very next CT_CHECKPOINT call). The
	// resulting garbage fails JSON.parse() in _onEvent(), which is caught
	// and silently swallowed — explaining why "ready" (and every other
	// event this function sends: discoveryHosts, registFinished, etc.)
	// could complete on the C++ side but never actually arrive in JS.
	// MAIN_THREAD_EM_ASM blocks this worker until the main thread has
	// actually finished running the callback, keeping json alive throughout.
	// Asynchronous hand-off of a heap copy (see ct_post_to_js). This used to
	// be a synchronous MAIN_THREAD_EM_ASM, which ran the app's JS handlers
	// *inside* Emscripten's proxied-call processing on the UI thread; any
	// lock wait there stalls all proxied calls - including the Tizen socket
	// layer's synchronous create/close round-trips - and froze the app.
	ct_post_to_js(0, json.c_str());
#else
	ct_async_logf( "[event] %s\n", json.c_str());
#endif
}

std::string JsonEscape(const char *s)
{
	std::string out;
	if(!s)
		return out;
	for(const char *p = s; *p; p++)
	{
		switch(*p)
		{
			case '"': out += "\\\""; break;
			case '\\': out += "\\\\"; break;
			case '\n': out += "\\n"; break;
			case '\r': out += "\\r"; break;
			case '\t': out += "\\t"; break;
			default:
				if(static_cast<unsigned char>(*p) < 0x20)
				{
					char buf[8];
					std::snprintf(buf, sizeof(buf), "\\u%04x", *p);
					out += buf;
				}
				else
					out += *p;
		}
	}
	return out;
}

void EmitEvent(const char *type, const std::string &payload_json_fields = "")
{
	std::string json = "{\"type\":\"";
	json += type;
	json += "\"";
	if(!payload_json_fields.empty())
	{
		json += ",";
		json += payload_json_fields;
	}
	json += "}";
	EmitJson(json);
}

// ---------------------------------------------------------------------------
// Global state (a Tizen TV app streams exactly one session at a time)
// ---------------------------------------------------------------------------

struct BridgeState
{
	ChiakiLog log;

	// session
	ChiakiSession session;
	bool session_active = false;
	// Set while the app deliberately tears a session down, so the QUIT event
	// chiaki raises during join isn't reported to JS as a fresh disconnect.
	std::atomic<bool> session_stopping{false};
	ChiakiOpusDecoder opus_decoder;
	bool opus_decoder_active = false;
	// Current session's player. Players are NEVER destroyed: on-TV logs
	// showed that destroying Samsung's EMSS player crashes or freezes the
	// app whenever it happens (right at disconnect, or at the start of the
	// next connection). One player per latency mode is created on first use
	// and reused for every stream (Stop() between sessions, Start() again).
	chiaki_tizen::EmssPlayer *player = nullptr;
	// Stopped players from earlier sessions. Never deleted (destroying
	// Samsung's EMSS objects crashed the app); a fresh player is needed for
	// every session because an EMSS source can't be re-attached once the UI
	// has detached it from the <video> element (DECODER_ERROR_NOT_SUPPORTED,
	// setup never completes -> black screen on the second connection).
	std::vector<chiaki_tizen::EmssPlayer *> retired_players;
	ChiakiControllerState controller_state;
	// Latest controller state from JS, handed to the worker. The browser main
	// thread must never call into chiaki directly: doing so raced with session
	// teardown (use-after-fini of the session's mutexes) and could freeze the
	// UI when the console disconnected.
	std::mutex pending_controller_mutex;
	ChiakiControllerState pending_controller;
	std::atomic<bool> controller_flush_queued{false};

	// discovery
	ChiakiDiscoveryService discovery;
	bool discovery_active = false;

	// registration
	ChiakiRegist regist;
	bool regist_active = false;

	// PSN remote-play transport (over-the-internet)
	ws_client *psn_ws = nullptr;
	std::thread psn_ws_thread;
	std::atomic<bool> psn_ws_running{false};
	// Bumped on every open/close so a detached old listener thread can tell it
	// has been superseded and must not touch shared state or emit events.
	std::atomic<unsigned> psn_ws_gen{0};
	int psn_ctrl_fd = -1;
	int psn_data_fd = -1;

	// live stream stats (for the on-screen HUD)
	unsigned stream_w = 0, stream_h = 0, stream_fps = 0;
	bool stream_hdr = false;
	uint64_t stat_bytes = 0, stat_frames = 0;
	std::chrono::steady_clock::time_point stat_t0;
	bool first_video_reported = false;
	bool first_audio_reported = false;
	std::atomic<uint64_t> video_samples{0};
	std::atomic<uint64_t> audio_frames{0};
	std::atomic<uint64_t> video_append_failures{0};
	std::atomic<uint64_t> frames_lost_total{0};
};

BridgeState *g_state = nullptr;
// UI preference only; no platform calls on the browser thread.
std::atomic<bool> g_ultra_low_latency{true};

// TEMPORARY: the pthread worker main()/ct_init() run on — every ct_* entry
// point that can touch a socket needs to actually execute here, not
// wherever JS happened to call it from (see CT_DISPATCH_TO_WORKER).
// Captured once in main(), which is on this exact thread by construction.
#ifdef __EMSCRIPTEN__
pthread_t g_worker_thread;
#endif

// Generic closure dispatch onto the worker: capture argument copies
// (std::string by value for anything the caller only guarantees for the
// duration of the cwrap call) and run the whole body over there. chiaki-ng
// copies what it keeps (regist strdups info.host, discoveryservice strdups
// send_host, session resolves the host to addrinfos during init), so
// captures only need to outlive the dispatched call itself — which the
// heap-allocated std::function guarantees.
void ClosureTrampoline(void *p)
{
	auto *fn = static_cast<std::function<void()> *>(p);
	(*fn)();
	delete fn;
}

void DispatchToWorker(std::function<void()> fn)
{
	CT_DISPATCH_TO_WORKER(ClosureTrampoline, new std::function<void()>(std::move(fn)));
}

// ---------------------------------------------------------------------------
// Network debug log ("Debug log to computer" in Settings).
//
// Sends every log line as a UDP datagram to a receiver on the user's computer
// (tools/debug_log_receiver.py). Lines are queued and sent by a dedicated
// native thread, so logging keeps working even if the browser main thread is
// frozen — which is exactly when the on-TV log can't be read. A heartbeat
// line reports how long ago the main (UI) thread last checked in.
// ---------------------------------------------------------------------------
namespace rlog {
std::mutex mtx;
std::condition_variable cv;
std::deque<std::string> queue;
std::atomic<bool> enabled{false};
std::atomic<bool> thread_running{false};
struct sockaddr_in addr;
std::atomic<unsigned> addr_gen{0}; // bumped when the target changes
int fd = -1;                       // owned by SenderThread only
void ReportStatus(bool ok, const std::string &reason);
std::atomic<long long> main_heartbeat_ms{0};
std::atomic<unsigned> seq{0};
const auto t0 = std::chrono::steady_clock::now();

long long NowMs()
{
	return std::chrono::duration_cast<std::chrono::milliseconds>(
		std::chrono::steady_clock::now() - t0).count();
}

} // namespace rlog

// ---------------------------------------------------------------------------
// Native trace: crash-surviving log written WITHOUT the UI thread.
// Every native log line / step marker goes into a lock-free ring buffer in
// shared wasm memory. A dedicated pthread runs a JS interval (in its own
// worker) that copies the latest lines into IndexedDB every 300 ms, so even
// if the UI thread freezes, the next launch can show what the native side
// was doing and how long the UI thread had been unresponsive.
// ---------------------------------------------------------------------------
namespace ntrace {
constexpr int kSlots = 128;
constexpr int kLen = 200;
char buf[kSlots][kLen];
std::atomic<unsigned> seq{0};
std::atomic<int> ui_heartbeat_ms{0};
std::atomic<bool> persister_started{false};

void Push(const char *src, const char *msg)
{
	unsigned n = seq.fetch_add(1);
	char *slot = buf[n % kSlots];
	std::snprintf(slot, kLen, "+%lldms [%s] %s", (long long)rlog::NowMs(), src, msg ? msg : "");
}

void StartPersister()
{
	if(persister_started.exchange(true))
		return;
	std::thread([]() {
		EM_ASM({
			var seqPtr = $0; var bufPtr = $1; var slots = $2; var len = $3; var hbPtr = $4;
			var db = null; var lastSeq = -1; var lastWrite = 0;
			try {
				var r = indexedDB.open('ctCrashLog', 1);
				r.onupgradeneeded = function() { r.result.createObjectStore('kv'); };
				r.onsuccess = function() { db = r.result; };
			} catch (e) {}
			setInterval(function() {
				if (!db) return;
				var seq = Atomics.load(HEAPU32, seqPtr >> 2);
				var now = _ct_now_ms();
				var hb = Atomics.load(HEAP32, hbPtr >> 2);
				var stalled = hb && (now - hb) > 1500;
				if (seq === lastSeq && !(stalled && Date.now() - lastWrite > 2000)) return;
				lastSeq = seq;
				lastWrite = Date.now();
				var n = Math.min(seq, 70); var lines = [];
				for (var i = seq - n; i < seq; i++) lines.push(UTF8ToString(bufPtr + (i % slots) * len));
				lines.push('[trace] UI thread last responded ' + (hb ? (now - hb) : -1) + 'ms ago');
				try {
					db.transaction('kv', 'readwrite').objectStore('kv').put(
						{ savedAt: new Date().toISOString(), source: 'native trace', lines: lines },
						'nativeTrace');
				} catch (e) {}
			}, 300);
		}, (int)(intptr_t)&seq, (int)(intptr_t)&buf[0][0], kSlots, kLen, (int)(intptr_t)&ui_heartbeat_ms);
	}).detach();
}
} // namespace ntrace

extern "C" EMSCRIPTEN_KEEPALIVE int ct_now_ms() { return (int)rlog::NowMs(); }
extern "C" void ct_ntrace(const char *msg) { ntrace::Push("emss", msg); }

namespace rlog {
void Push(const char *src, const std::string &line)
{
	ntrace::Push(src, line.c_str());
	if(!enabled.load())
		return;
	char prefix[64];
	std::snprintf(prefix, sizeof(prefix), "%06u +%lldms [%s] ",
		seq.fetch_add(1) , NowMs(), src);
	std::lock_guard<std::mutex> lock(mtx);
	queue.push_back(std::string(prefix) + line);
	if(queue.size() > 4000)
		queue.pop_front();
	cv.notify_one();
}

void SenderThread()
{
	// The socket is created, connected and used on this thread only: Tizen's
	// socket extension may not allow a socket to be used from a different
	// thread than the one that created it.
	long long last_hb = 0;
	unsigned seen_gen = 0;
	unsigned sent_ok = 0, send_errors = 0;
	bool reported_first = false;
	for(;;)
	{
		std::deque<std::string> batch;
		struct sockaddr_in to;
		{
			std::unique_lock<std::mutex> lock(mtx);
			cv.wait_for(lock, std::chrono::milliseconds(500), []() { return !queue.empty(); });
			batch.swap(queue);
			to = addr;
		}
		if(!enabled.load())
			continue;
		unsigned gen = addr_gen.load();
		if(gen != seen_gen || fd < 0)
		{
			seen_gen = gen;
			if(fd >= 0)
				close(fd);
			fd = socket(AF_INET, SOCK_DGRAM, 0);
			if(fd < 0)
			{
				ReportStatus(false, std::string("socket: ") + strerror(errno));
				enabled = false;
				continue;
			}
			if(connect(fd, reinterpret_cast<struct sockaddr *>(&to), sizeof(to)) != 0)
			{
				ReportStatus(false, std::string("connect: ") + strerror(errno));
				close(fd);
				fd = -1;
				enabled = false;
				continue;
			}
			sent_ok = send_errors = 0;
			reported_first = false;
		}
		int sock = fd;
		long long now = NowMs();
		if(now - last_hb >= 2000)
		{
			last_hb = now;
			long long hb = main_heartbeat_ms.load();
			char line[160];
			std::snprintf(line, sizeof(line),
				"%06u +%lldms [heartbeat] worker alive; UI thread last seen %lldms ago",
				seq.fetch_add(1), now, hb ? now - hb : -1);
			batch.push_back(line);
		}
		for(auto &l : batch)
		{
			size_t n = l.size() > 1400 ? 1400 : l.size();
			ssize_t r = send(sock, l.data(), n, 0);
			if(r < 0)
			{
				int err = errno;
				if(++send_errors == 1 || (send_errors % 200) == 0)
					ReportStatus(false, std::string("send failed: ") + strerror(err) +
						" (" + std::to_string(send_errors) + " errors)");
			}
			else
				sent_ok++;
		}
		if(!reported_first && sent_ok > 0)
		{
			reported_first = true;
			ReportStatus(true, "sent " + std::to_string(sent_ok) + " lines");
		}
	}
}
} // namespace rlog

void rlog::ReportStatus(bool ok, const std::string &reason)
{
	std::string r;
	for(char c : reason)
		if(c != '"' && c != '\\')
			r += c;
	// Asynchronous hand-off with a heap copy (freed by JS), so a frozen UI
	// thread can never block the log sender.
	std::string json = std::string("{\"type\":\"debugLogStatus\",\"ok\":") +
		(ok ? "true" : "false") + ",\"reason\":\"" + r + "\"}";
	ct_post_to_js(0, json.c_str());
}

#define CT_RLOG(...) do { \
		char _rl[512]; std::snprintf(_rl, sizeof(_rl), __VA_ARGS__); \
		rlog::Push("native", _rl); \
	} while(0)

void LogCb(ChiakiLogLevel level, const char *msg, void *user)
{
	if(msg)
	{
		char lvl[2] = { chiaki_log_level_char(level), 0 };
		rlog::Push(lvl[0] == 'V' ? "chiaki:V" : (std::string("chiaki:") + lvl).c_str(), msg);
	}
	(void)user;
	// The Takion reliable-UDP layer can emit these every 100-200ms per
	// packet while the stream is running. On TV the debug HUD is tiny and
	// expensive to repaint, so keep the high-value logs and collapse this
	// expected transport chatter to an occasional heartbeat.
	static std::atomic<unsigned> suppressed_transport_logs{0};
	if(msg && (std::strstr(msg, "Takion Send Buffer re-sending packet") ||
		std::strstr(msg, "Takion dropping data with seq num") ||
		std::strstr(msg, "Detected missing or corrupt frame") ||
		std::strstr(msg, "StreamConnection reporting corrupt frame") ||
		std::strstr(msg, "Missing unit") ||
		std::strstr(msg, "Video FEC failure") ||
		std::strstr(msg, "Failed to complete frame") ||
		std::strstr(msg, "Video receiver could not flush frame") ||
		std::strstr(msg, "Frame Processor received") ||
		std::strstr(msg, "FEC failed") ||
		std::strstr(msg, "Clamping reported packet loss") ||
		std::strstr(msg, "Requested key stream for key pos") ||
		std::strstr(msg, "Already requested a higher key pos") ||
		std::strstr(msg, "Takion Send Buffer overflow") ||
		std::strstr(msg, "CTRL RECEIVED") ||
		std::strstr(msg, "Ctrl received Heartbeat") ||
		std::strstr(msg, "offset 0  1  2  3  4  5  6") ||
		std::strstr(msg, "     0 ") ||
		std::strstr(msg, "0123456789abcdef")))
	{
		unsigned count = suppressed_transport_logs.fetch_add(1, std::memory_order_relaxed) + 1;
		if((count & 0x7f) == 0)
			ct_async_logf( "[chiaki:%c] suppressed %u repeated stream recovery logs\n",
				chiaki_log_level_char(level), count);
		return;
	}
	ct_async_logf( "[chiaki:%c] %s\n", chiaki_log_level_char(level), msg);
}

// ---------------------------------------------------------------------------
// Session callbacks (invoked on chiaki's threads)
// ---------------------------------------------------------------------------

bool VideoSampleCb(uint8_t *buf, size_t buf_size, int32_t frames_lost, bool frame_recovered, void *user)
{
	auto *state = static_cast<BridgeState *>(user);
	if(!state->player)
		return true;

	state->video_samples++;
	if(!state->first_video_reported)
	{
		state->first_video_reported = true;
		char fields[128];
		std::snprintf(fields, sizeof(fields),
			"\"name\":\"firstVideo\",\"bytes\":%zu,\"lost\":%d,\"recovered\":%s",
			buf_size, frames_lost, frame_recovered ? "true" : "false");
		EmitEvent("streamMilestone", fields);
	}

	// Live stats for the HUD: accumulate bytes/frames, emit ~1×/sec.
	state->stat_bytes += buf_size;
	state->stat_frames++;
	auto now = std::chrono::steady_clock::now();
	double elapsed = std::chrono::duration<double>(now - state->stat_t0).count();
	if(elapsed >= 1.0)
	{
		int kbps = (int)((state->stat_bytes * 8.0 / 1000.0) / elapsed + 0.5);
		int fps = (int)(state->stat_frames / elapsed + 0.5);
		char fields[224];
		std::snprintf(fields, sizeof(fields),
			"\"kbps\":%d,\"fps\":%d,\"width\":%u,\"height\":%u,\"hdr\":%s",
			kbps, fps, state->stream_w, state->stream_h,
			state->stream_hdr ? "true" : "false");
		EmitEvent("streamStats", fields);
		state->stat_bytes = 0;
		state->stat_frames = 0;
		state->stat_t0 = now;
	}

	// Returning false makes chiaki report frame corruption and request an
	// IDR frame from the console — exactly what we want both before the
	// first key frame and after an append failure.
	bool ok = state->player->PushVideoAccessUnit(buf, buf_size, frames_lost);
	if(!ok)
		state->video_append_failures++;
	if(frames_lost > 0)
		state->frames_lost_total += static_cast<uint64_t>(frames_lost);
	if(!ok || frames_lost || frame_recovered)
	{
		ct_async_logf(
			"[ct_av] video sample issue size=%zu ok=%d lost=%d recovered=%d\n",
			buf_size, ok ? 1 : 0, frames_lost, frame_recovered ? 1 : 0);
		char fields[160];
		std::snprintf(fields, sizeof(fields),
			"\"kind\":\"video\",\"ok\":%s,\"bytes\":%zu,\"lost\":%d,\"recovered\":%s",
			ok ? "true" : "false", buf_size, frames_lost,
			frame_recovered ? "true" : "false");
		EmitEvent("streamIssue", fields);
	}
	return ok;
}

void OpusSettingsCb(uint32_t channels, uint32_t rate, void *user)
{
	auto *state = static_cast<BridgeState *>(user);
	if(!state->player)
		return;
	chiaki_tizen::AudioConfig cfg;
	cfg.channels = channels;
	cfg.sample_rate = rate;
	state->player->SetAudioConfig(cfg);
	char fields[96];
	std::snprintf(fields, sizeof(fields), "\"channels\":%u,\"rate\":%u", channels, rate);
	EmitEvent("audioSettings", fields);
}

	void OpusFrameCb(int16_t *buf, size_t samples_count, void *user)
	{
	auto *state = static_cast<BridgeState *>(user);
	if(!state->player)
		return;
	unsigned channels = state->opus_decoder.audio_header.channels;
	if(channels == 0)
		channels = 2;
	state->audio_frames++;
	if(!state->first_audio_reported)
	{
		state->first_audio_reported = true;
		char fields[128];
		std::snprintf(fields, sizeof(fields),
			"\"name\":\"firstAudio\",\"samples\":%zu,\"channels\":%u",
			samples_count, channels);
		EmitEvent("streamMilestone", fields);
	}
	// opus_decode() returns samples per channel; the PCM buffer itself is
	// interleaved, and EmssPlayer expects this per-channel sample count.
		state->player->PushAudioPcm(buf, samples_count);
	}

	std::string RegisteredHostFields(ChiakiRegisteredHost *host)
	{
		char rp_key_b64[CHIAKI_RPCRYPT_KEY_SIZE * 2 + 8] = {0};
		char regist_key_b64[sizeof(host->rp_regist_key) * 2 + 8] = {0};
		chiaki_base64_encode(host->rp_key, sizeof(host->rp_key),
			rp_key_b64, sizeof(rp_key_b64));
		chiaki_base64_encode(reinterpret_cast<uint8_t *>(host->rp_regist_key),
			sizeof(host->rp_regist_key), regist_key_b64, sizeof(regist_key_b64));

		std::string fields = "\"success\":true";
		fields += ",\"serverNickname\":\"";
		fields += JsonEscape(host->server_nickname);
		fields += "\",\"rpKeyB64\":\"";
		fields += rp_key_b64;
		fields += "\",\"registKeyB64\":\"";
		fields += regist_key_b64;
		fields += "\",\"target\":";
		fields += std::to_string(static_cast<int>(host->target));
		return fields;
	}

	void SessionEventCb(ChiakiEvent *event, void *user)
	{
	auto *state = static_cast<BridgeState *>(user);
	switch(event->type)
	{
		case CHIAKI_EVENT_CONNECTED:
			EmitEvent("connected");
			break;
		case CHIAKI_EVENT_LOGIN_PIN_REQUEST:
		{
			std::string fields = "\"incorrect\":";
			fields += event->login_pin_request.pin_incorrect ? "true" : "false";
			EmitEvent("loginPinRequest", fields);
			break;
		}
		case CHIAKI_EVENT_RUMBLE:
		{
			char fields[64];
			std::snprintf(fields, sizeof(fields), "\"left\":%u,\"right\":%u",
				event->rumble.left, event->rumble.right);
			EmitEvent("rumble", fields);
			break;
		}
			case CHIAKI_EVENT_QUIT:
		{
			if(state)
			{
				char summary[224];
				std::snprintf(summary, sizeof(summary),
					"\"videoSamples\":%llu,\"audioFrames\":%llu,"
					"\"videoAppendFailures\":%llu,\"framesLostTotal\":%llu",
					static_cast<unsigned long long>(state->video_samples.load()),
					static_cast<unsigned long long>(state->audio_frames.load()),
					static_cast<unsigned long long>(state->video_append_failures.load()),
					static_cast<unsigned long long>(state->frames_lost_total.load()));
				EmitEvent("streamSummary", summary);
			}
			std::string fields = "\"reason\":\"";
			fields += JsonEscape(chiaki_quit_reason_string(event->quit.reason));
			fields += "\",\"isError\":";
			fields += chiaki_quit_reason_is_error(event->quit.reason) ? "true" : "false";
				if(!state || !state->session_stopping.load())
					EmitEvent("quit", fields);
				break;
			}
			case CHIAKI_EVENT_REGIST:
			{
				std::string fields = RegisteredHostFields(&event->host);
				EmitEvent("autoRegistFinished", fields);
				break;
			}
			case CHIAKI_EVENT_NICKNAME_RECEIVED:
		{
			std::string fields = "\"nickname\":\"";
			fields += JsonEscape(event->server_nickname);
			fields += "\"";
			EmitEvent("nickname", fields);
			break;
		}
		default:
			break;
	}
}

// ---------------------------------------------------------------------------
// Discovery callback
// ---------------------------------------------------------------------------

void DiscoveryCb(ChiakiDiscoveryHost *hosts, size_t hosts_count, void *user)
{
	(void)user;
	if(g_state)
		CHIAKI_LOGI(&g_state->log, "discovery callback: %zu host(s) reported", hosts_count);
	std::string json = "{\"type\":\"discoveryHosts\",\"hosts\":[";
	for(size_t i = 0; i < hosts_count; i++)
	{
		const ChiakiDiscoveryHost &h = hosts[i];
		if(i)
			json += ",";
		json += "{";
		json += "\"state\":\"";
		json += (h.state == CHIAKI_DISCOVERY_HOST_STATE_READY) ? "ready"
			: (h.state == CHIAKI_DISCOVERY_HOST_STATE_STANDBY) ? "standby" : "unknown";
		json += "\"";
		auto add = [&json](const char *key, const char *val) {
			json += ",\"";
			json += key;
			json += "\":\"";
			json += JsonEscape(val ? val : "");
			json += "\"";
		};
		add("hostAddr", h.host_addr);
		add("hostName", h.host_name);
		add("hostType", h.host_type);
		add("hostId", h.host_id);
		add("runningApp", h.running_app_name);
		json += "}";
	}
	json += "]}";
	EmitJson(json);
}

std::string SocketProbeJson()
{
	int fd = socket(AF_INET, SOCK_DGRAM, 0);
	if(fd < 0)
	{
		int e = errno;
		char buf[160];
		std::snprintf(buf, sizeof(buf),
			"\"ok\":false,\"stage\":\"socket\",\"fd\":-1,\"errno\":%d", e);
		return std::string("{") + buf + "}";
	}

	int rcvbuf = 256 * 1024;
	int set_rcvbuf = setsockopt(fd, SOL_SOCKET, SO_RCVBUF, &rcvbuf, sizeof(rcvbuf));
	int set_rcvbuf_errno = set_rcvbuf == 0 ? 0 : errno;
	int effective_rcvbuf = 0;
	socklen_t effective_rcvbuf_len = sizeof(effective_rcvbuf);
	if(getsockopt(fd, SOL_SOCKET, SO_RCVBUF, &effective_rcvbuf, &effective_rcvbuf_len) != 0)
		effective_rcvbuf = -1;

	sockaddr_in addr{};
	addr.sin_family = AF_INET;
	addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
	addr.sin_port = 0;
	if(bind(fd, reinterpret_cast<sockaddr *>(&addr), sizeof(addr)) != 0)
	{
		int e = errno;
		close(fd);
		char buf[256];
		std::snprintf(buf, sizeof(buf),
			"\"ok\":false,\"stage\":\"bind\",\"fd\":%d,\"errno\":%d,"
			"\"setRcvbuf\":%d,\"setRcvbufErrno\":%d,\"effectiveRcvbuf\":%d",
			fd, e, set_rcvbuf, set_rcvbuf_errno, effective_rcvbuf);
		return std::string("{") + buf + "}";
	}

	sockaddr_in bound{};
	socklen_t bound_len = sizeof(bound);
	if(getsockname(fd, reinterpret_cast<sockaddr *>(&bound), &bound_len) != 0)
	{
		int e = errno;
		close(fd);
		char buf[256];
		std::snprintf(buf, sizeof(buf),
			"\"ok\":false,\"stage\":\"getsockname\",\"fd\":%d,\"errno\":%d,"
			"\"setRcvbuf\":%d,\"setRcvbufErrno\":%d,\"effectiveRcvbuf\":%d",
			fd, e, set_rcvbuf, set_rcvbuf_errno, effective_rcvbuf);
		return std::string("{") + buf + "}";
	}

	const uint8_t ping = 0x42;
	ssize_t sent = sendto(fd, &ping, sizeof(ping), 0,
		reinterpret_cast<sockaddr *>(&bound), sizeof(bound));
	int send_errno = sent == static_cast<ssize_t>(sizeof(ping)) ? 0 : errno;

	uint8_t got = 0;
	ssize_t recvd = -1;
	int recv_errno = 0;
	for(int i = 0; i < 20; i++)
	{
		fd_set readable;
		FD_ZERO(&readable);
		FD_SET(fd, &readable);
		timeval timeout{0, 5000};
		int ready = select(fd + 1, &readable, nullptr, nullptr, &timeout);
		if(ready == 0) continue;
		if(ready < 0) { recv_errno = errno; break; }
		recvd = recvfrom(fd, &got, sizeof(got), 0, nullptr, nullptr);
		if(recvd > 0)
		{
			recv_errno = 0;
			break;
		}
		recv_errno = errno;
		std::this_thread::sleep_for(std::chrono::milliseconds(5));
	}
	close(fd);

	bool ok = sent == static_cast<ssize_t>(sizeof(ping)) && recvd == 1 && got == ping;
	char buf[384];
	std::snprintf(buf, sizeof(buf),
		"\"ok\":%s,\"stage\":\"%s\",\"fd\":%d,\"port\":%u,"
		"\"setRcvbuf\":%d,\"setRcvbufErrno\":%d,\"effectiveRcvbuf\":%d,"
		"\"sent\":%zd,\"sendErrno\":%d,\"received\":%zd,\"recvErrno\":%d",
		ok ? "true" : "false", ok ? "ok" : "send-recv", fd,
		static_cast<unsigned>(ntohs(bound.sin_port)),
		set_rcvbuf, set_rcvbuf_errno, effective_rcvbuf,
		sent, send_errno, recvd, recv_errno);
	return std::string("{") + buf + "}";
}

void CompatProbeImpl()
{
	auto ver = samsung::wasm::EmssVersionInfo::Create();
	samsung::html::HTMLMediaElement media_element("stream-video");
	samsung::wasm::ElementaryMediaStreamSource source(
		samsung::wasm::ElementaryMediaStreamSource::LatencyMode::kLow,
		samsung::wasm::ElementaryMediaStreamSource::RenderingMode::kMediaElement);
	samsung::wasm::ElementaryAudioTrackConfig audio_track_config{
		"audio/webm; codecs=\"pcm\"",
		{},
		samsung::wasm::SampleFormat::kS16,
		samsung::wasm::ChannelLayout::kStereo,
		48000,
	};
	auto audio_validation = samsung::wasm::ElementaryMediaTrack::ValidateAudioConfig(audio_track_config);
	std::string fields;
	fields.reserve(640);
	fields += "\"emss\":";
	fields += ver.has_emss ? "true" : "false";
	fields += ",\"legacyEmss\":";
	fields += ver.has_legacy_emss ? "true" : "false";
	fields += ",\"ultraLow\":";
	fields += ver.has_ultra_low_latency ? "true" : "false";
	fields += ",\"lowLatencyVideoTexture\":";
	fields += ver.has_low_latency_video_texture ? "true" : "false";
	fields += ",\"decodingMode\":";
	fields += ver.has_decoding_mode ? "true" : "false";
	fields += ",\"configValidation\":";
	fields += ver.has_config_validation ? "true" : "false";
	fields += ",\"mediaElementValid\":";
	fields += media_element.IsValid() ? "true" : "false";
	fields += ",\"sourceValid\":";
	fields += source.IsValid() ? "true" : "false";
	char audio_buf[96];
	std::snprintf(audio_buf, sizeof(audio_buf),
		",\"audioValidationOk\":%s,\"audioValidationOp\":%d",
		audio_validation ? "true" : "false",
		static_cast<int>(audio_validation.operation_result));
	fields += audio_buf;
	fields += ",\"socket\":";
	fields += SocketProbeJson();
	EmitEvent("compatProbe", fields);
}

// ---------------------------------------------------------------------------
// Registration callback
// ---------------------------------------------------------------------------

void RegistCb(ChiakiRegistEvent *event, void *user)
{
	// TEMPORARY: chiaki-ng runs this from its own internal regist thread, not
	// from ct_regist_start()'s caller — confirms whether that thread ever
	// gets anywhere at all. Remove once diagnosed.
	CT_CHECKPOINT("RegistCb fired");
	CT_RLOG("RegistCb event type=%d", (int)event->type);
	auto *state = static_cast<BridgeState *>(user);
	switch(event->type)
	{
			case CHIAKI_REGIST_EVENT_TYPE_FINISHED_SUCCESS:
			{
				CT_CHECKPOINT("RegistCb success");
				ChiakiRegisteredHost *host = event->registered_host;
				EmitEvent("registFinished", RegisteredHostFields(host));
				break;
			}
		case CHIAKI_REGIST_EVENT_TYPE_FINISHED_FAILED:
			CT_CHECKPOINT("RegistCb failed");
			EmitEvent("registFinished", "\"success\":false");
			break;
		case CHIAKI_REGIST_EVENT_TYPE_FINISHED_CANCELED:
			CT_CHECKPOINT("RegistCb canceled");
			EmitEvent("registFinished", "\"success\":false,\"canceled\":true");
			break;
		default:
			break;
	}
	if(state->regist_active &&
		event->type != CHIAKI_REGIST_EVENT_TYPE_FINISHED_SUCCESS)
	{
		// keep object alive until ct_regist_stop() / next start
	}
}

} // namespace

// ===========================================================================
// Exported C ABI — called from JavaScript
// ===========================================================================

CT_EXPORT int ct_init()
{
	CT_CHECKPOINT("begin");
	if(g_state)
	{
		CT_CHECKPOINT("already initialized");
		return 0;
	}
	CT_CHECKPOINT("new BridgeState begin");
	g_state = new BridgeState();
	CT_CHECKPOINT("new BridgeState done");
	CT_CHECKPOINT("chiaki_log_init begin");
	chiaki_log_init(&g_state->log, CHIAKI_LOG_ALL & ~CHIAKI_LOG_VERBOSE, LogCb, nullptr);
	CT_CHECKPOINT("chiaki_log_init done");
	ntrace::StartPersister();
	CT_CHECKPOINT("controller_state_set_idle begin");
	chiaki_controller_state_set_idle(&g_state->controller_state);
	chiaki_controller_state_set_idle(&g_state->pending_controller);
	CT_CHECKPOINT("controller_state_set_idle done");
	CT_CHECKPOINT("chiaki_lib_init begin");
	ChiakiErrorCode err = chiaki_lib_init();
	CT_CHECKPOINT("chiaki_lib_init done");
	if(err != CHIAKI_ERR_SUCCESS)
	{
		CHIAKI_LOGE(&g_state->log, "chiaki_lib_init failed: %s", chiaki_error_string(err));
		CT_CHECKPOINT("chiaki_lib_init failed");
		return -1;
	}
	CT_CHECKPOINT("EmitEvent ready begin");
	EmitEvent("ready");
	CT_CHECKPOINT("EmitEvent ready done");
	return 0;
}

CT_EXPORT void ct_set_playback_mode(int compatibility_mode)
{
	g_ultra_low_latency.store(compatibility_mode == 0);
}

CT_EXPORT int ct_compat_probe()
{
	// Diagnostics only. Run on a throwaway thread rather than the shared
	// worker: the EMSS/socket probing used to sit in the worker queue *ahead
	// of* discovery at startup, so if it stalled on a given TV, discovery
	// (and everything after it) never ran.
	DispatchToWorker([]() {
		std::thread([]() { CompatProbeImpl(); }).detach();
	});
	return 0;
}

// --- Discovery -------------------------------------------------------------

// Dispatched to the worker like every socket-touching entry point (the
// discovery socket is created on the calling thread inside
// chiaki_discovery_service_init). Return value is just "queued".
// broadcast_addr: subnet-directed broadcast (e.g. "192.168.1.255") or global.
// hosts_csv: comma-separated known console IPs to ALSO ping directly (unicast),
// so the online/offline status works even where UDP broadcast is filtered or
// unsupported by the TV's socket extension.
CT_EXPORT int ct_discovery_start(const char *broadcast_addr, const char *hosts_csv)
{
	std::string addr = broadcast_addr ? broadcast_addr : "";
	std::string hosts = hosts_csv ? hosts_csv : "";
	DispatchToWorker([addr, hosts]() {
		if(!g_state || g_state->discovery_active)
			return;

		// chiaki's discovery service only sends to the extra targets
		// (broadcast_addrs) when send_addr is exactly 255.255.255.255. We
		// used to pass the subnet broadcast (x.y.z.255) as send_addr, which
		// silently disabled the unicast pings to saved consoles — so on
		// networks that drop one kind of broadcast (common between Wi-Fi and
		// wired clients) the console was never found. Always use the global
		// broadcast as send_addr and put the subnet broadcast + saved console
		// IPs in the target list, so all three are sent every ping.
		const std::string global_bcast = "255.255.255.255";
		std::string bcast = global_bcast;
		std::string subnet_bcast = (addr.empty() || addr == global_bcast) ? "" : addr;

		struct sockaddr_in send_sin;
		memset(&send_sin, 0, sizeof(send_sin));
		send_sin.sin_family = AF_INET;
		send_sin.sin_addr.s_addr = inet_addr(bcast.c_str());

		std::vector<struct sockaddr_storage> targets;
		std::string all_hosts = subnet_bcast;
		if(!hosts.empty())
		{
			if(!all_hosts.empty()) all_hosts += ",";
			all_hosts += hosts;
		}
		const std::string &hosts_list = all_hosts;
		size_t p = 0;
		while(p < hosts_list.size())
		{
			size_t comma = hosts_list.find(',', p);
			std::string ip = hosts_list.substr(p, comma == std::string::npos ? std::string::npos : comma - p);
			while(!ip.empty() && (ip.front() == ' ' || ip.front() == '\t')) ip.erase(ip.begin());
			while(!ip.empty() && (ip.back() == ' ' || ip.back() == '\t')) ip.pop_back();
			if(!ip.empty())
			{
				in_addr_t a = inet_addr(ip.c_str());
				if(a != INADDR_NONE)
				{
					struct sockaddr_in si;
					memset(&si, 0, sizeof(si));
					si.sin_family = AF_INET;
					si.sin_addr.s_addr = a;
					struct sockaddr_storage ss;
					memset(&ss, 0, sizeof(ss));
					memcpy(&ss, &si, sizeof(si));
					targets.push_back(ss);
				}
			}
			if(comma == std::string::npos) break;
			p = comma + 1;
		}

		ChiakiDiscoveryServiceOptions options = {};
		options.hosts_max = 32;
		options.host_drop_pings = 3;
		options.ping_ms = 500;
		options.ping_initial_ms = 100;
		options.cb = DiscoveryCb;
		options.cb_user = g_state;
		options.send_addr = reinterpret_cast<struct sockaddr_storage *>(&send_sin);
		options.send_addr_size = sizeof(send_sin);
		options.send_host = const_cast<char *>(bcast.c_str());
		if(!targets.empty())
		{
			options.broadcast_addrs = targets.data();
			options.broadcast_num = targets.size();
		}

		ChiakiErrorCode err = chiaki_discovery_service_init(&g_state->discovery, &options, &g_state->log);
		if(err != CHIAKI_ERR_SUCCESS)
		{
			CHIAKI_LOGE(&g_state->log, "discovery init failed: %s", chiaki_error_string(err));
			return;
		}
		g_state->discovery_active = true;
		CHIAKI_LOGI(&g_state->log,
			"discovery started; broadcast %s + subnet %s + %zu target(s) total (ports %d/%d)",
			bcast.c_str(), subnet_bcast.empty() ? "-" : subnet_bcast.c_str(), targets.size(),
			CHIAKI_DISCOVERY_PORT_PS4, CHIAKI_DISCOVERY_PORT_PS5);
	});
	return 0;
}

CT_EXPORT void ct_discovery_stop()
{
	// chiaki_discovery_service_fini joins the service thread — blocking,
	// which is illegal on the browser main thread; must run on the worker.
	DispatchToWorker([]() {
		if(!g_state || !g_state->discovery_active)
			return;
		CT_RLOG("discovery_stop: fini (joins discovery thread)");
		chiaki_discovery_service_fini(&g_state->discovery);
		g_state->discovery_active = false;
		CT_RLOG("discovery_stop: done");
	});
}

// --- Wakeup ----------------------------------------------------------------

CT_EXPORT int ct_wakeup(const char *host, const char *regist_key_b64, int ps5)
{
	std::string h = host ? host : "";
	std::string key_b64 = regist_key_b64 ? regist_key_b64 : "";
	DispatchToWorker([h, key_b64, ps5]() {
		if(!g_state)
			return;

		// The user credential is the regist key interpreted as a hex string.
		uint8_t regist_key[CHIAKI_SESSION_AUTH_SIZE] = {0};
		size_t key_size = sizeof(regist_key);
		if(chiaki_base64_decode(key_b64.c_str(), key_b64.size(), regist_key, &key_size) != CHIAKI_ERR_SUCCESS)
		{
			CHIAKI_LOGE(&g_state->log, "wakeup: bad regist key");
			return;
		}
		char key_str[CHIAKI_SESSION_AUTH_SIZE + 1] = {0};
		memcpy(key_str, regist_key, CHIAKI_SESSION_AUTH_SIZE);
		uint64_t credential = strtoull(key_str, nullptr, 16);

		CT_RLOG("wakeup: sending to %s", h.c_str());
		ChiakiErrorCode err = chiaki_discovery_wakeup(&g_state->log, nullptr, h.c_str(), credential, ps5 != 0);
		CT_RLOG("wakeup: send returned %d", (int)err);
		if(err != CHIAKI_ERR_SUCCESS)
			CHIAKI_LOGE(&g_state->log, "wakeup failed: %s", chiaki_error_string(err));
	});
	return 0;
}

// --- Registration (pairing) -------------------------------------------------

namespace
{

// Every exit path emits "registFinished" on failure — since ct_regist_start()
// below now dispatches asynchronously and can't return a synchronous result
// (see CT_DISPATCH_TO_WORKER), this is the only way JS finds out an attempt
// never actually started. Success/failure of the pairing exchange itself
// still arrives later via RegistCb -> "registFinished" same as before.
void RegistStartImpl(const char *host, int ps5, const char *psn_account_id_b64, uint32_t pin)
{
	CT_CHECKPOINT("regist_start begin");
	if(!g_state || g_state->regist_active)
	{
		CT_CHECKPOINT("regist_start bad state");
		EmitEvent("registFinished", "\"success\":false,\"error\":\"internal error (bad state)\"");
		return;
	}

	ChiakiRegistInfo info = {};
	info.target = ps5 ? CHIAKI_TARGET_PS5_1 : CHIAKI_TARGET_PS4_10;
	info.host = host;
	info.broadcast = false;
	info.psn_online_id = nullptr;
	info.pin = pin;
	info.console_pin = 0;
	info.holepunch_info = nullptr;
	info.rudp = nullptr;

	size_t account_id_size = sizeof(info.psn_account_id);
	CT_CHECKPOINT("regist_start base64 decode begin");
	if(chiaki_base64_decode(psn_account_id_b64, strlen(psn_account_id_b64),
		info.psn_account_id, &account_id_size) != CHIAKI_ERR_SUCCESS
		|| account_id_size != CHIAKI_PSN_ACCOUNT_ID_SIZE)
	{
		CT_CHECKPOINT("regist_start bad PSN account id");
		EmitEvent("registFinished", "\"success\":false,\"error\":\"bad PSN account id\"");
		return;
	}
	CT_CHECKPOINT("regist_start base64 decode done");

	CT_CHECKPOINT("chiaki_regist_start begin");
	ChiakiErrorCode err = chiaki_regist_start(&g_state->regist, &g_state->log, &info, RegistCb, g_state);
	CT_CHECKPOINT("chiaki_regist_start done");
	if(err != CHIAKI_ERR_SUCCESS)
	{
		CT_CHECKPOINT("chiaki_regist_start failed");
		EmitEvent("registFinished", "\"success\":false,\"error\":\"could not start pairing\"");
		return;
	}
	g_state->regist_active = true;
	CT_CHECKPOINT("regist_start dispatched");
}

} // namespace

CT_EXPORT int ct_regist_start(const char *host, int ps5, const char *psn_account_id_b64, uint32_t pin)
{
	// std::string copies in the capture — the caller's pointers (from
	// Module.cwrap's string marshaling) are only valid for the duration of
	// this call, long gone by the time the closure runs on the worker.
	std::string h = host ? host : "";
	std::string account = psn_account_id_b64 ? psn_account_id_b64 : "";
	DispatchToWorker([h, ps5, account, pin]() {
		RegistStartImpl(h.c_str(), ps5, account.c_str(), pin);
	});
	return 0; // queued — actual outcome always arrives via "registFinished"
}

CT_EXPORT void ct_regist_stop()
{
	// chiaki_regist_stop/fini join the regist thread — blocking, illegal on
	// the browser main thread; must run on the worker.
	DispatchToWorker([]() {
		if(!g_state || !g_state->regist_active)
			return;
		CT_RLOG("regist_stop: chiaki_regist_stop");
		chiaki_regist_stop(&g_state->regist);
		CT_RLOG("regist_stop: chiaki_regist_fini (joins regist thread)");
		chiaki_regist_fini(&g_state->regist);
		g_state->regist_active = false;
		CT_RLOG("regist_stop: done");
	});
}

// --- Network debug log --------------------------------------------------------

// Point the network debug log at ip:port (empty ip = off). Socket work runs on
// the worker/sender thread — never the browser main thread.
CT_EXPORT void ct_debug_log_target(const char *ip, int port)
{
	std::string target = ip ? ip : "";
	DispatchToWorker([target, port]() {
		if(target.empty() || port <= 0)
		{
			rlog::enabled = false;
			return;
		}
		struct sockaddr_in a;
		memset(&a, 0, sizeof(a));
		a.sin_family = AF_INET;
		a.sin_port = htons((uint16_t)port);
		if(inet_pton(AF_INET, target.c_str(), &a.sin_addr) != 1)
		{
			rlog::enabled = false;
			EmitEvent("debugLogStatus", "\"ok\":false,\"reason\":\"bad IP address\"");
			return;
		}
		{
			std::lock_guard<std::mutex> lock(rlog::mtx);
			rlog::addr = a;
		}
		rlog::addr_gen++;
		rlog::enabled = true;
		if(!rlog::thread_running.exchange(true))
			std::thread(rlog::SenderThread).detach();
		rlog::Push("native", "network debug log connected to " + target + ":" + std::to_string(port));
		EmitEvent("debugLogStatus", "\"ok\":null,\"reason\":\"sending to " + target + "\"");
	});
}

namespace { void ReleasePlayer(); }

// UI is leaving the stream screen: release the video player if no session is
// using it. Replies with a "videoReleased" event once it's safe to touch the
// <video> element.
CT_EXPORT void ct_release_video()
{
	DispatchToWorker([]() {
		if(!g_state || g_state->session_active)
			return; // session teardown will release it and emit the event
		ReleasePlayer();
	});
}

// Called from the UI thread: queue one JS-side log line (no socket work here).
CT_EXPORT void ct_debug_log(const char *line)
{
	if(line)
		rlog::Push("js", line);
}

// Called from the UI thread ~2x/second so the heartbeat can show whether the
// UI thread is still running.
CT_EXPORT void ct_debug_heartbeat()
{
	rlog::main_heartbeat_ms = rlog::NowMs();
	ntrace::ui_heartbeat_ms = (int)rlog::NowMs();
}

// --- Streaming session -------------------------------------------------------

namespace
{

// Worker-thread only. Stop the current player and silence it for good; it is
// kept (never destroyed) but never used again.
void RetirePlayer()
{
	if(!g_state || !g_state->player)
		return;
	g_state->player->Stop();
	g_state->player->Retire();
	g_state->retired_players.push_back(g_state->player);
	g_state->player = nullptr;
	CT_RLOG("player retired (%zu kept)", g_state->retired_players.size());
}

// Worker-thread only. Retire the current player and tell the UI it may detach
// the <video> element's source, which releases the TV's hardware video layer.
void ReleasePlayer()
{
	if(g_state && g_state->player)
	{
		RetirePlayer();
	}
	// Asynchronous: never make the worker wait on the UI thread during
	// teardown (a synchronous hand-off here is a deadlock risk).
	ct_post_to_js(0, "{\"type\":\"videoReleased\"}");
}

// Worker-thread only. Fully tears down the current session (if any) so the
// next start begins from a clean slate. Previously a session that ended on its
// own (console closed it, network drop, PS-menu quit) left session_active=true
// until JS happened to call ct_session_stop, so the *next* connection was
// rejected with "internal error (bad state)" — the "only connects once" bug.
void TeardownSession()
{
	if(!g_state || !g_state->session_active)
		return;
	CT_RLOG("teardown: begin");
	g_state->session_stopping = true;
	// Stop the player first so no more frames are pushed while the session
	// winds down; it is destroyed below once the session is gone.
	if(g_state->player)
		g_state->player->Stop();
	CT_RLOG("teardown: player stopped; chiaki_session_stop");
	chiaki_session_stop(&g_state->session);
	CT_RLOG("teardown: chiaki_session_join");
	chiaki_session_join(&g_state->session);
	CT_RLOG("teardown: joined");
	if(g_state->opus_decoder_active)
	{
		chiaki_opus_decoder_fini(&g_state->opus_decoder);
		g_state->opus_decoder_active = false;
	}
	CT_RLOG("teardown: chiaki_session_fini");
	chiaki_session_fini(&g_state->session);
	// Stop the (persistent) player and let the UI release the video layer.
	ReleasePlayer();
	g_state->session_active = false;
	g_state->session_stopping = false;
	CT_RLOG("teardown: done");
}

// Dispatched to the worker: chiaki_session_init resolves the host via
// getaddrinfo (needs working host bindings) and chiaki_session_start spawns
// the session thread. Like RegistStartImpl, every failure path must emit an
// event ("quit") — the async ct_session_start below can't return a result,
// so app.js learns of start failures the same way it learns of runtime
// disconnects.
	void SessionStartImpl(const char *host, int ps5,
		const char *regist_key_b64, const char *morning_b64,
		int resolution_preset, int fps_preset, int hdr,
	int bitrate_kbps, int codec_value,
	ChiakiHolepunchSession holepunch)
{
	// HEVC is PS5-only; never request it for a PS4 even if stale settings ask.
	ChiakiCodec requested_codec = CHIAKI_CODEC_H264;
	if(ps5 != 0)
	{
		if(codec_value == CHIAKI_CODEC_H265_HDR || hdr != 0)
			requested_codec = CHIAKI_CODEC_H265_HDR;
		else if(codec_value == CHIAKI_CODEC_H265)
			requested_codec = CHIAKI_CODEC_H265;
	}
	bool want_hevc = requested_codec == CHIAKI_CODEC_H265
		|| requested_codec == CHIAKI_CODEC_H265_HDR;
	bool want_hdr = requested_codec == CHIAKI_CODEC_H265_HDR;
	CT_RLOG("session_start: begin (worker)");
	if(g_state && g_state->session_active)
	{
		CHIAKI_LOGI(&g_state->log, "previous session still allocated; tearing it down before reconnecting");
		TeardownSession();
	}
	if(!g_state || g_state->session_active)
	{
		EmitEvent("quit", "\"reason\":\"internal error (bad state)\",\"isError\":true");
		return;
	}

	ChiakiConnectInfo connect_info = {};
	connect_info.ps5 = ps5 != 0;
	connect_info.host = host;
	// The EMSS player's codec is fixed up-front from the *requested* profile, so
	// a silent server-side downgrade (HEVC -> H.264) would feed the wrong codec
	// into an already-configured decoder. Allow downgrade only on the plain
	// H.264 path, where there is nothing lower to fall back to anyway.
	connect_info.video_profile_auto_downgrade = !want_hevc;
	// Remote (over-internet) play: the holepunch session carries the punched
	// CTRL/DATA sockets + console address. NULL on the local-network path, in
	// which case chiaki connects to `host` directly (unchanged behavior).
	connect_info.holepunch_session = holepunch;
	connect_info.enable_keyboard = false;
	connect_info.enable_dualsense = false;
	connect_info.rudp_sock = nullptr;
	connect_info.packet_loss_max = 0.05;
	connect_info.enable_idr_on_fec_failure = true;

	size_t key_size = sizeof(connect_info.regist_key);
	if(chiaki_base64_decode(regist_key_b64, strlen(regist_key_b64),
		reinterpret_cast<uint8_t *>(connect_info.regist_key), &key_size) != CHIAKI_ERR_SUCCESS)
	{
		EmitEvent("quit", "\"reason\":\"bad regist key\",\"isError\":true");
		return;
	}
	size_t morning_size = sizeof(connect_info.morning);
	if(chiaki_base64_decode(morning_b64, strlen(morning_b64),
		connect_info.morning, &morning_size) != CHIAKI_ERR_SUCCESS
		|| morning_size != sizeof(connect_info.morning))
	{
		EmitEvent("quit", "\"reason\":\"bad rp key\",\"isError\":true");
		return;
	}

	chiaki_connect_video_profile_preset(&connect_info.video_profile,
		static_cast<ChiakiVideoResolutionPreset>(resolution_preset),
		static_cast<ChiakiVideoFPSPreset>(fps_preset));

	if(bitrate_kbps > 0)
		connect_info.video_profile.bitrate = static_cast<unsigned int>(bitrate_kbps);
	connect_info.video_profile.codec = requested_codec;

	chiaki_tizen::VideoConfig video_cfg;
	video_cfg.width = connect_info.video_profile.width;
	video_cfg.height = connect_info.video_profile.height;
	video_cfg.fps = static_cast<unsigned>(fps_preset);
	video_cfg.h265 = want_hevc;
	video_cfg.hdr = want_hdr;

	// Seed HUD stats for this session.
	g_state->stream_w = video_cfg.width;
	g_state->stream_h = video_cfg.height;
	g_state->stream_fps = video_cfg.fps;
	g_state->stream_hdr = video_cfg.hdr;
	g_state->stat_bytes = 0;
	g_state->stat_frames = 0;
	g_state->stat_t0 = std::chrono::steady_clock::now();
	g_state->first_video_reported = false;
	g_state->first_audio_reported = false;
	g_state->video_samples = 0;
	g_state->audio_frames = 0;
	g_state->video_append_failures = 0;
	g_state->frames_lost_total = 0;

	if(g_state->player)
	{
		RetirePlayer();
	}
	CT_RLOG("session_start: creating player (ultra_low=%d)", g_ultra_low_latency.load() ? 1 : 0);
	g_state->player = new chiaki_tizen::EmssPlayer("stream-video", g_ultra_low_latency.load());
	CT_RLOG("session_start: player Start");
	if(!g_state->player->Start(video_cfg, chiaki_tizen::AudioConfig{}))
	{
		RetirePlayer();
		EmitEvent("quit", "\"reason\":\"video player failed to start\",\"isError\":true");
		return;
	}

	CT_RLOG("session_start: chiaki_session_init");
	ChiakiErrorCode err = chiaki_session_init(&g_state->session, &connect_info, &g_state->log);
	if(err != CHIAKI_ERR_SUCCESS)
	{
		CHIAKI_LOGE(&g_state->log, "session init failed: %s", chiaki_error_string(err));
		RetirePlayer();
		EmitEvent("quit", "\"reason\":\"session init failed\",\"isError\":true");
		return;
	}

	chiaki_opus_decoder_init(&g_state->opus_decoder, &g_state->log);
	g_state->opus_decoder_active = true;
	chiaki_opus_decoder_set_cb(&g_state->opus_decoder, OpusSettingsCb, OpusFrameCb, g_state);
	ChiakiAudioSink audio_sink;
	chiaki_opus_decoder_get_sink(&g_state->opus_decoder, &audio_sink);
	chiaki_session_set_audio_sink(&g_state->session, &audio_sink);

	chiaki_session_set_video_sample_cb(&g_state->session, VideoSampleCb, g_state);
	chiaki_session_set_event_cb(&g_state->session, SessionEventCb, g_state);

	CT_RLOG("session_start: chiaki_session_start");
	err = chiaki_session_start(&g_state->session);
	CT_RLOG("session_start: chiaki_session_start returned %d", (int)err);
	if(err != CHIAKI_ERR_SUCCESS)
	{
		CHIAKI_LOGE(&g_state->log, "session start failed: %s", chiaki_error_string(err));
		chiaki_opus_decoder_fini(&g_state->opus_decoder);
		g_state->opus_decoder_active = false;
		chiaki_session_fini(&g_state->session);
		RetirePlayer();
		EmitEvent("quit", "\"reason\":\"session start failed\",\"isError\":true");
		return;
	}

		g_state->session_active = true;
	}

	bool DecodeB64Exact(const char *src, uint8_t *dst, size_t expected)
	{
		size_t size = expected;
		return src && chiaki_base64_decode(src, strlen(src), dst, &size) == CHIAKI_ERR_SUCCESS
			&& size == expected;
	}

	void AutoRegistStartRemoteImpl(int ps5,
		const char *psn_account_id_b64,
		const char *data1_b64, const char *data2_b64, const char *custom_data1_b64,
		int ctrl_fd, int data_fd, const char *ps_ip, int ps_ctrl_port, const char *local_ip)
	{
		TeardownSession();
		if(!g_state || g_state->session_active)
		{
			EmitEvent("autoRegistFinished", "\"success\":false,\"error\":\"internal error (bad state)\"");
			return;
		}

		ChiakiHolepunchRegistInfo rinfo;
		memset(&rinfo, 0, sizeof(rinfo));
		if(!DecodeB64Exact(data1_b64, rinfo.data1, sizeof(rinfo.data1))
			|| !DecodeB64Exact(data2_b64, rinfo.data2, sizeof(rinfo.data2))
			|| !DecodeB64Exact(custom_data1_b64, rinfo.custom_data1, sizeof(rinfo.custom_data1)))
		{
			EmitEvent("autoRegistFinished", "\"success\":false,\"error\":\"bad remote registration data\"");
			return;
		}
		if(local_ip && *local_ip)
		{
			strncpy(rinfo.regist_local_ip, local_ip, sizeof(rinfo.regist_local_ip) - 1);
			rinfo.regist_local_ip[sizeof(rinfo.regist_local_ip) - 1] = '\0';
		}

		if(g_state->psn_ctrl_fd == ctrl_fd)
			g_state->psn_ctrl_fd = -1;
		if(g_state->psn_data_fd == data_fd)
			g_state->psn_data_fd = -1;

		ChiakiHolepunchSession hp = ct_holepunch_bridge_new(
			ctrl_fd, data_fd, ps_ip ? ps_ip : "", (uint16_t)ps_ctrl_port, &rinfo);
		if(!hp)
		{
			EmitEvent("autoRegistFinished", "\"success\":false,\"error\":\"holepunch bridge alloc failed\"");
			return;
		}

		ChiakiConnectInfo connect_info = {};
		connect_info.ps5 = ps5 != 0;
		connect_info.host = ps_ip;
		connect_info.auto_regist = true;
		connect_info.holepunch_session = hp;
		connect_info.enable_keyboard = false;
		connect_info.enable_dualsense = false;
		connect_info.rudp_sock = nullptr;
		connect_info.packet_loss_max = 0.05;
		connect_info.enable_idr_on_fec_failure = true;
		connect_info.video_profile_auto_downgrade = true;
		chiaki_connect_video_profile_preset(&connect_info.video_profile,
			CHIAKI_VIDEO_RESOLUTION_PRESET_720p, CHIAKI_VIDEO_FPS_PRESET_30);
		connect_info.video_profile.codec = CHIAKI_CODEC_H264;

		if(!DecodeB64Exact(psn_account_id_b64, connect_info.psn_account_id,
			sizeof(connect_info.psn_account_id)))
		{
			chiaki_holepunch_session_fini(hp);
			EmitEvent("autoRegistFinished", "\"success\":false,\"error\":\"bad PSN account id\"");
			return;
		}

		ChiakiErrorCode err = chiaki_session_init(&g_state->session, &connect_info, &g_state->log);
		if(err != CHIAKI_ERR_SUCCESS)
		{
			chiaki_holepunch_session_fini(hp);
			EmitEvent("autoRegistFinished", "\"success\":false,\"error\":\"session init failed\"");
			return;
		}
		chiaki_session_set_event_cb(&g_state->session, SessionEventCb, g_state);
		err = chiaki_session_start(&g_state->session);
		if(err != CHIAKI_ERR_SUCCESS)
		{
			chiaki_session_fini(&g_state->session);
			EmitEvent("autoRegistFinished", "\"success\":false,\"error\":\"session start failed\"");
			return;
		}
		g_state->session_active = true;
	}

	} // namespace

CT_EXPORT int ct_session_start(const char *host, int ps5,
	const char *regist_key_b64, const char *morning_b64,
	int resolution_preset, int fps_preset, int hdr,
	int bitrate_kbps, int codec_value)
{
	std::string h = host ? host : "";
	std::string key_b64 = regist_key_b64 ? regist_key_b64 : "";
	std::string morning = morning_b64 ? morning_b64 : "";
	DispatchToWorker([h, ps5, key_b64, morning, resolution_preset, fps_preset, hdr,
		bitrate_kbps, codec_value]() {
		SessionStartImpl(h.c_str(), ps5, key_b64.c_str(), morning.c_str(),
			resolution_preset, fps_preset, hdr, bitrate_kbps, codec_value,
			/*holepunch=*/nullptr);
	});
	return 0; // queued — failures arrive via the "quit" event
}

// Remote (over-the-internet) session start. The JS signaling layer + WASM
// transport have, by this point, punched a CTRL and a DATA socket to the
// console and learned its address; their fds are passed here. We wrap them in
// the holepunch adapter (holepunch_bridge.c) and run the same session path as
// local play — chiaki drives the adapter for the control/data sockets.
//
// NOTE: the transport that produces ctrl_fd/data_fd (STUN + candidate check
// over the Tizen Sockets Extension, driven by the JS signaling state machine)
// is the next integration step; until it exists nothing calls this. The
// regist-info fields are zeroed here — an already-paired console (we hold its
// regist_key/morning) does not need the remote-registration data1/data2.
CT_EXPORT int ct_session_start_remote(int ps5,
	const char *regist_key_b64, const char *morning_b64,
	int resolution_preset, int fps_preset, int hdr,
	int bitrate_kbps, int codec_value,
	int ctrl_fd, int data_fd, const char *ps_ip, int ps_ctrl_port)
{
	std::string key_b64 = regist_key_b64 ? regist_key_b64 : "";
	std::string morning = morning_b64 ? morning_b64 : "";
	std::string ip = ps_ip ? ps_ip : "";
	DispatchToWorker([ps5, key_b64, morning, resolution_preset, fps_preset, hdr,
		bitrate_kbps, codec_value, ctrl_fd, data_fd, ip, ps_ctrl_port]() {
		ChiakiHolepunchRegistInfo rinfo;
		memset(&rinfo, 0, sizeof(rinfo));
		if(g_state)
		{
			if(g_state->psn_ctrl_fd == ctrl_fd)
				g_state->psn_ctrl_fd = -1;
			if(g_state->psn_data_fd == data_fd)
				g_state->psn_data_fd = -1;
		}
		ChiakiHolepunchSession hp = ct_holepunch_bridge_new(
			ctrl_fd, data_fd, ip.c_str(), (uint16_t)ps_ctrl_port, &rinfo);
		if(!hp)
		{
			EmitEvent("quit", "\"reason\":\"holepunch bridge alloc failed\",\"isError\":true");
			return;
		}
		// On success chiaki owns the holepunch session and finis it via
		// chiaki_session_fini; on an early failure inside SessionStartImpl the
		// adapter is cleaned up there in a follow-up (TODO: wire fini on the
		// pre-session_init error paths).
		SessionStartImpl(ip.c_str(), ps5, key_b64.c_str(), morning.c_str(),
			resolution_preset, fps_preset, hdr, bitrate_kbps, codec_value, hp);
	});
	return 0;
}

CT_EXPORT int ct_auto_regist_start_remote(int ps5,
	const char *psn_account_id_b64,
	const char *data1_b64, const char *data2_b64, const char *custom_data1_b64,
	int ctrl_fd, int data_fd, const char *ps_ip, int ps_ctrl_port, const char *local_ip)
{
	std::string account = psn_account_id_b64 ? psn_account_id_b64 : "";
	std::string data1 = data1_b64 ? data1_b64 : "";
	std::string data2 = data2_b64 ? data2_b64 : "";
	std::string custom = custom_data1_b64 ? custom_data1_b64 : "";
	std::string ip = ps_ip ? ps_ip : "";
	std::string local = local_ip ? local_ip : "";
	DispatchToWorker([ps5, account, data1, data2, custom, ctrl_fd, data_fd, ip, ps_ctrl_port, local]() {
		AutoRegistStartRemoteImpl(ps5, account.c_str(), data1.c_str(), data2.c_str(),
			custom.c_str(), ctrl_fd, data_fd, ip.c_str(), ps_ctrl_port, local.c_str());
	});
	return 0;
}

// ===========================================================================
// PSN remote-play transport surface (the WASM half of the signaling).
// The JS state machine (app/js/psn-signaling.js) owns OAuth + the REST calls
// and drives these for the parts JS can't do: the authenticated push
// WebSocket, STUN, and the UDP hole-punch. All run on the worker thread.
// ===========================================================================

static std::string b64(const uint8_t *data, size_t len)
{
	if(!len)
		return std::string();
	size_t olen = 0;
	std::string out(((len + 2) / 3) * 4 + 1, '\0');
	if(mbedtls_base64_encode(reinterpret_cast<unsigned char *>(&out[0]), out.size(),
		&olen, data, len) != 0)
		return std::string();
	out.resize(olen);
	return out;
}

static void PsnCloseFd(int &fd)
{
	if(fd >= 0)
	{
		close(fd);
		fd = -1;
	}
}

static void PsnUdpReset()
{
	if(!g_state)
		return;
	PsnCloseFd(g_state->psn_ctrl_fd);
	PsnCloseFd(g_state->psn_data_fd);
}

static int PsnUdpFdForPortType(int port_type)
{
	if(!g_state)
		return -1;
	return port_type == 0 ? g_state->psn_ctrl_fd : g_state->psn_data_fd;
}

// Runs on its own worker thread for the lifetime of the push channel.
static void PsnWsListen(std::string token, std::string fqdn, unsigned gen)
{
	auto current = [gen]() { return g_state && g_state->psn_ws_gen.load() == gen; };
	std::string auth = "Authorization: Bearer " + token;
	const char *headers[] = {
		auth.c_str(),
		"Sec-WebSocket-Protocol: np-pushpacket",
		"User-Agent: WebSocket++/0.8.2",
		"X-PSN-APP-TYPE: REMOTE_PLAY",
		"X-PSN-APP-VER: RemotePlay/1.0",
		"X-PSN-KEEP-ALIVE-STATUS-TYPE: 3",
		"X-PSN-OS-VER: Windows/10.0",
		"X-PSN-PROTOCOL-VERSION: 2.1",
		"X-PSN-RECONNECTION: false",
	};
	ws_config cfg;
	memset(&cfg, 0, sizeof(cfg));
	cfg.host = fqdn.c_str();
	cfg.port = "443";
	cfg.path = "/np/pushNotification";
	cfg.headers = headers;
	cfg.n_headers = (int)(sizeof(headers) / sizeof(headers[0]));
	cfg.verify_peer = 0; // TODO: bundle Sony CA roots and verify
	cfg.timeout_ms = 0;

	ws_client *c = nullptr;
	ws_status s = ws_connect(&cfg, &c);
	if(s != WS_OK)
	{
		// Previously psn_ws_running stayed true here, so every later
		// ct_psn_ws_open was silently ignored and remote connects timed out
		// waiting for psnWsOpen until the app was restarted.
		if(current())
		{
			g_state->psn_ws_running = false;
			EmitEvent("psnWsClosed", std::string("\"reason\":\"") + ws_strerror(s) + "\"");
		}
		return;
	}
	if(!current())
	{
		ws_close(c);
		return;
	}
	g_state->psn_ws = c;
	EmitEvent("psnWsOpen");

	std::vector<uint8_t> buf(65536);
	int opcode = 0;
	size_t n = 0;
	int consecutive_errors = 0;
	while(current() && g_state->psn_ws_running.load())
	{
		ws_status r = ws_recv(c, buf.data(), buf.size(), &opcode, &n);
		if(r == WS_ERR_CLOSED)
			break;
		if(r != WS_OK)
		{
			// Don't spin forever on a dead socket.
			if(++consecutive_errors >= 20)
				break;
			continue;
		}
		consecutive_errors = 0;
		if(!current())
			break;
		if(opcode == WS_OP_TEXT || opcode == WS_OP_BIN)
			EmitEvent("psnNotification", "\"data\":\"" + b64(buf.data(), n) + "\"");
	}
	bool was_current = current();
	if(was_current)
	{
		g_state->psn_ws = nullptr;
		g_state->psn_ws_running = false;
	}
	ws_close(c);
	if(was_current)
		EmitEvent("psnWsClosed", "\"reason\":\"ended\"");
}

// Worker-thread only: abandon the current push listener (if any). The old
// thread is detached; the generation bump stops it touching shared state.
static void PsnWsStop()
{
	if(!g_state)
		return;
	g_state->psn_ws_gen++;
	g_state->psn_ws_running = false;
	g_state->psn_ws = nullptr;
	if(g_state->psn_ws_thread.joinable())
		g_state->psn_ws_thread.detach();
}

// Open the authenticated push WebSocket (JS cannot set the required headers).
// Re-opening replaces any previous channel instead of being ignored.
CT_EXPORT int ct_psn_ws_open(const char *token, const char *fqdn)
{
	std::string t = token ? token : "";
	std::string f = fqdn ? fqdn : "";
	DispatchToWorker([t, f]() {
		if(!g_state)
			return;
		PsnWsStop();
		unsigned gen = g_state->psn_ws_gen.load();
		g_state->psn_ws_running = true;
		g_state->psn_ws_thread = std::thread(PsnWsListen, t, f, gen);
	});
	return 0;
}

CT_EXPORT void ct_psn_ws_close()
{
	DispatchToWorker([]() { PsnWsStop(); });
}

// Discover our public IP:port mappings (candidates) via STUN, retaining the
// exact sockets so the later hole-punch uses the same NAT mappings.
CT_EXPORT int ct_psn_stun_gather(const char *host, const char *port)
{
	std::string h = host ? host : "";
	std::string p = (port && *port) ? port : "3478";
	DispatchToWorker([h, p]() {
		PsnUdpReset();
		if(!g_state)
		{
			EmitEvent("psnStun", "\"error\":\"bridge not initialized\"");
			return;
		}

		int ctrl_fd = socket(AF_INET, SOCK_DGRAM, 0);
		int data_fd = socket(AF_INET, SOCK_DGRAM, 0);
		if(ctrl_fd < 0 || data_fd < 0)
		{
			if(ctrl_fd >= 0)
				close(ctrl_fd);
			if(data_fd >= 0)
				close(data_fd);
			EmitEvent("psnStun", "\"error\":\"socket failed\"");
			return;
		}

		char ctrl_ip[64] = {0}, data_ip[64] = {0};
		uint16_t ctrl_pub = 0, ctrl_local = 0, data_pub = 0, data_local = 0;
		stun_status ctrl = stun_query_fd(ctrl_fd, h.c_str(), p.c_str(), 4000,
			ctrl_ip, sizeof(ctrl_ip), &ctrl_pub, &ctrl_local);
		stun_status data = stun_query_fd(data_fd, h.c_str(), p.c_str(), 4000,
			data_ip, sizeof(data_ip), &data_pub, &data_local);
		if(ctrl != STUN_OK || data != STUN_OK)
		{
			close(ctrl_fd);
			close(data_fd);
			std::string err = "\"error\":\"";
			err += ctrl != STUN_OK ? stun_strerror(ctrl) : stun_strerror(data);
			err += "\"";
			EmitEvent("psnStun", err);
			return;
		}

		g_state->psn_ctrl_fd = ctrl_fd;
		g_state->psn_data_fd = data_fd;
		char fields[512];
		std::snprintf(fields, sizeof(fields),
			"\"ip\":\"%s\",\"port\":%u,\"localPort\":%u,"
			"\"candidates\":["
			"{\"ip\":\"%s\",\"port\":%u,\"localPort\":%u,\"portType\":0},"
			"{\"ip\":\"%s\",\"port\":%u,\"localPort\":%u,\"portType\":1}]",
			ctrl_ip, ctrl_pub, ctrl_local,
			ctrl_ip, ctrl_pub, ctrl_local,
			data_ip, data_pub, data_local);
		EmitEvent("psnStun", fields);
	});
	return 0;
}

// Hole-punch to the console's candidates. candidates_csv is "ip:port,ip:port".
// The signaling values come from psn-signaling.js: hashed_local is our random
// per-session 20-byte id (base64); hashed_console + sids are parsed from the
// console's answer message.
CT_EXPORT int ct_psn_punch(const char *candidates_csv, int port_type /*0=ctrl,1=data*/,
	const char *hashed_local_b64, const char *hashed_console_b64,
	int sid_local, int sid_console)
{
	std::string csv = candidates_csv ? candidates_csv : "";
	std::string hl_b64 = hashed_local_b64 ? hashed_local_b64 : "";
	std::string hc_b64 = hashed_console_b64 ? hashed_console_b64 : "";
	DispatchToWorker([csv, port_type, hl_b64, hc_b64, sid_local, sid_console]() {
		// parse "ip:port,ip:port,..."
		std::vector<std::string> ips;
		std::vector<uint16_t> ports;
		size_t i = 0;
		while(i < csv.size())
		{
			size_t comma = csv.find(',', i);
			std::string tok = csv.substr(i, comma == std::string::npos ? std::string::npos : comma - i);
			size_t colon = tok.rfind(':');
			if(colon != std::string::npos)
			{
				ips.push_back(tok.substr(0, colon));
				ports.push_back((uint16_t)atoi(tok.c_str() + colon + 1));
			}
			if(comma == std::string::npos)
				break;
			i = comma + 1;
		}
		if(ips.empty())
		{
			EmitEvent("psnPunch", "\"error\":\"no candidates\"");
			return;
		}
		std::vector<punch_candidate> cands(ips.size());
		for(size_t k = 0; k < ips.size(); k++)
		{
			cands[k].ip = ips[k].c_str();
			cands[k].port = ports[k];
		}

		int fd = PsnUdpFdForPortType(port_type);
		if(fd < 0)
		{
			EmitEvent("psnPunch", "\"error\":\"missing retained UDP socket\"");
			return;
		}

		punch_ids ids;
		memset(&ids, 0, sizeof(ids));
		ids.sid_local = (uint16_t)sid_local;
		ids.sid_console = (uint16_t)sid_console;
		size_t hl = sizeof(ids.hashed_id_local);
		chiaki_base64_decode(hl_b64.c_str(), hl_b64.size(), ids.hashed_id_local, &hl);
		size_t hc = sizeof(ids.hashed_id_console);
		chiaki_base64_decode(hc_b64.c_str(), hc_b64.size(), ids.hashed_id_console, &hc);
		int selected = -1;
		punch_status s = punch_run(fd, cands.data(), cands.size(),
			&ids, 500, 20, &selected);
		if(s == PUNCH_OK)
		{
			if(port_type == 0)
				g_state->psn_ctrl_fd = fd;
			else
				g_state->psn_data_fd = fd;
			char fields[128];
			std::snprintf(fields, sizeof(fields),
				"\"fd\":%d,\"selected\":%d,\"portType\":%d", fd, selected, port_type);
			EmitEvent("psnPunch", fields);
		}
		else
		{
			if(g_state)
			{
				if(port_type == 0)
					PsnCloseFd(g_state->psn_ctrl_fd);
				else
					PsnCloseFd(g_state->psn_data_fd);
			}
			EmitEvent("psnPunch", std::string("\"error\":\"") + punch_strerror(s) + "\"");
		}
	});
	return 0;
}

CT_EXPORT void ct_session_stop()
{
	// chiaki_session_join blocks until the session thread exits — illegal on
	// the browser main thread; must run on the worker. Idempotent: safe to call
	// after the session already quit on its own.
	DispatchToWorker([]() { TeardownSession(); });
}

CT_EXPORT void ct_session_set_login_pin(const char *pin)
{
	std::string p = pin ? pin : "";
	DispatchToWorker([p]() {
		if(!g_state || !g_state->session_active)
			return;
		chiaki_session_set_login_pin(&g_state->session,
			reinterpret_cast<const uint8_t *>(p.c_str()), p.size());
	});
}

// --- Controller input --------------------------------------------------------

CT_EXPORT void ct_controller_state(uint32_t buttons,
	int l2, int r2, int left_x, int left_y, int right_x, int right_y)
{
	// Called from the browser main thread at ~60 Hz. Only record the latest
	// state here; the worker applies it. At most one flush is queued at a
	// time, so a busy worker (e.g. during teardown) can't be flooded.
	if(!g_state)
		return;
	{
		std::lock_guard<std::mutex> lock(g_state->pending_controller_mutex);
		ChiakiControllerState &s = g_state->pending_controller;
		s.buttons = buttons;
		s.l2_state = static_cast<uint8_t>(l2);
		s.r2_state = static_cast<uint8_t>(r2);
		s.left_x = static_cast<int16_t>(left_x);
		s.left_y = static_cast<int16_t>(left_y);
		s.right_x = static_cast<int16_t>(right_x);
		s.right_y = static_cast<int16_t>(right_y);
	}
	if(g_state->controller_flush_queued.exchange(true))
		return;
	DispatchToWorker([]() {
		if(!g_state)
			return;
		g_state->controller_flush_queued = false;
		ChiakiControllerState s;
		{
			std::lock_guard<std::mutex> lock(g_state->pending_controller_mutex);
			s = g_state->pending_controller;
		}
		if(!g_state->session_active || g_state->session_stopping.load())
			return;
		g_state->controller_state = s;
		chiaki_session_set_controller_state(&g_state->session, &g_state->controller_state);
	});
}

// --- Entry point --------------------------------------------------------------

int main()
{
	CT_CHECKPOINT("main begin");
#ifdef __EMSCRIPTEN__
	g_worker_thread = pthread_self();
	EM_ASM(noExitRuntime = true);
#endif
	CT_CHECKPOINT("main: noExitRuntime set");
	ct_init();
	CT_CHECKPOINT("main: ct_init returned");
	return 0;
}
