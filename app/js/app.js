/* chiaki-tizen — app logic.
 *
 * Talks to the WASM module through the ct_* C ABI (Module.ccall) and receives
 * events back as JSON via window.ChiakiTizen._onEvent(). All heavy lifting
 * (protocol, crypto, A/V) happens in WASM / the TV media pipeline; this file
 * is UI state, remote-control navigation and controller input.
 */
'use strict';

(function() {

// ---------------------------------------------------------------------------
// Chiaki controller button bitmask (must match chiaki/controller.h)
// ---------------------------------------------------------------------------
var BTN = {
  CROSS: 1 << 0, MOON: 1 << 1, BOX: 1 << 2, PYRAMID: 1 << 3,
  DPAD_LEFT: 1 << 4, DPAD_RIGHT: 1 << 5, DPAD_UP: 1 << 6, DPAD_DOWN: 1 << 7,
  L1: 1 << 8, R1: 1 << 9, L3: 1 << 10, R3: 1 << 11,
  OPTIONS: 1 << 12, SHARE: 1 << 13, TOUCHPAD: 1 << 14, PS: 1 << 15
};

// Tizen TV remote keycodes
var KEY = {
  LEFT: 37, UP: 38, RIGHT: 39, DOWN: 40, ENTER: 13, BACK: 10009,
  RED: 403, GREEN: 404, YELLOW: 405, BLUE: 406,
  PLAY: 415, PAUSE: 19, PLAYPAUSE: 10252, STOP: 413,
  REWIND: 412, FASTFORWARD: 417, EXIT: 10182,
  CHANNEL_UP: 427, CHANNEL_DOWN: 428 // TEMPORARY: scroll #ct-debug-log
};

var C = null; // ccall shorthands, filled when the module is ready
var REMOTE_PLAY_INTERNET_ENABLED = true;
var PSN_AUTH_ENABLED = true;
var PSN_RAW_TOKEN_FIELD_ENABLED = false;
var LOCAL_PAIRING_ACCOUNT_KEY = 'localPairingAccountId';
var SPLASH_MIN_VISIBLE_MS = 1400;
var splashShownAt = (window.__ctSplashShownAt && Number(window.__ctSplashShownAt)) || Date.now();
var splashHideTimer = null;
var CODEC_H264 = 0;
var CODEC_H265 = 1;
var CODEC_H265_HDR = 2;

function nowMs() {
  return Date.now();
}

function reportDiag(kind, detail) {
  if (window.__ctReport)
    window.__ctReport(kind, detail);
}

function samsungTvYearFromModel(text) {
  text = String(text || '').toUpperCase();
  // Common Samsung TV codes: T=2020, A=2021, B=2022, C=2023, D=2024,
  // F=2025. Examples: QN90C, S95D, LS03A, TU7000.
  var m = text.match(/\b(?:QN|QE|QA|UN|UE|UA|GU|GQ)?\d{2,3}(?:QN|Q|S|LST|LS)\d{2,4}(T|A|B|C|D|F)(?=\d|[A-Z]|$)/);
  if (!m)
    m = text.match(/\b(?:QN|QE|QA|UN|UE|UA|GU|GQ|KU|KD)?\d{2,3}[A-Z]*?(T|A|B|C|D|F)(?=\d|[A-Z]|$)/);
  if (!m)
    m = text.match(/\b(?:LST|LS|Q[A-Z]?|S)\d{2,3}(T|A|B|C|D|F)(?=\d|[A-Z]|$)/);
  if (!m)
    return null;
  var years = { T: 2020, A: 2021, B: 2022, C: 2023, D: 2024, F: 2025 };
  return years[m[1]] || null;
}

function detectTvModelYear() {
  var bits = [];
  if (window.tizen && tizen.systeminfo) {
    [
      'http://tizen.org/system/model_name',
      'http://tizen.org/system/model',
      'http://tizen.org/system/build.string'
    ].forEach(function(key) {
      try {
        var val = tizen.systeminfo.getCapability(key);
        if (val) bits.push(val);
      } catch (e) {}
    });
  }
  bits.push(navigator.userAgent || '');
  for (var i = 0; i < bits.length; i++) {
    var year = samsungTvYearFromModel(bits[i]);
    if (year) return year;
  }
  return null;
}

function applyAutoPerformanceUi() {
  var year = detectTvModelYear();
  state.tvModelYear = year;
  // Keep the fast UI for unknown/older sets. Only restore richer effects when
  // the model is confidently 2024+.
  if (year && year >= 2024)
    document.body.classList.remove('perf-ui');
  else
    document.body.classList.add('perf-ui');
  if (window.__ctReport)
    window.__ctReport('ui', 'performance mode ' +
      (document.body.classList.contains('perf-ui') ? 'on' : 'off') +
      (year ? ' tvYear=' + year : ' tvYear=unknown'));
}

var state = {
  moduleReady: false,
  moduleFailed: false,
  moduleStatus: 'Loading Chiaki core',
  screen: 'consoles',
  streaming: false,
  discovered: {},        // hostId -> discovery info
  consoleListSignature: '',
  consoleListRenderTimer: null,
  tvModelYear: null,
  natProbePending: false,
  natProbeTimer: null,
  natStatus: 'idle',
  registTargetHost: null,
  autoRegistActive: false,
  gamepadTimer: null,
  currentIsPs5: false,
  currentIsRemote: false,
  currentVideoProfile: null,
  bitrateOverlayOpen: false,
  lastFailureStage: 'none',
  lastFailureReason: '',
  compatProbe: null,
  socketProbe: null,
  streamMilestones: {},
  streamIssues: [],
  streamSummary: null,
  remoteButtons: 0,      // buttons held via TV remote during stream
  tvIp: '',              // TV's own IPv4, used to tell LAN consoles from remote ones
  discoveryStartedAt: 0, // first discovery start this launch
  pendingConnectTimer: null
};

applyAutoPerformanceUi();

// ---------------------------------------------------------------------------
// Persistence (localStorage is fully supported in Tizen web apps)
// ---------------------------------------------------------------------------
function loadConsoles() {
  try { return JSON.parse(localStorage.getItem('consoles') || '[]'); }
  catch (e) { return []; }
}
function saveConsoles(list) {
  localStorage.setItem('consoles', JSON.stringify(list));
  schedulePersistentBackup();
}
// A console's identity is host + PSN account, so the same console can be saved
// twice under two different accounts (each with its own registration).
function consoleId(host, accountB64) {
  return (host || '') + '|' + (accountB64 || ''); // '|' safe: not in IPv4/base64
}
function entryId(c) { return c.id || consoleId(c.host, c.accountB64); }

function upsertConsole(entry) {
  var list = loadConsoles();
  if (!entry.id) entry.id = consoleId(entry.host, entry.accountB64);
  var i = list.findIndex(function(c) { return entryId(c) === entry.id; });
  if (i >= 0) list[i] = Object.assign(list[i], entry);
  else list.push(entry);
  saveConsoles(list);
}
function removeConsoleById(id) {
  saveConsoles(loadConsoles().filter(function(c) { return entryId(c) !== id; }));
  state.consoleListSignature = '';
  renderConsoleList();
  if (typeof restartDiscovery === 'function') restartDiscovery();
}
function findConsoleById(id) {
  return loadConsoles().find(function(c) { return entryId(c) === id; });
}

function dedupeConsoles(list) {
  var out = [], seen = {};
  list.forEach(function(c) {
    var id = entryId(c);
    if (seen[id] == null) {
      seen[id] = out.length;
      out.push(c);
    } else {
      out[seen[id]] = Object.assign(out[seen[id]], c);
    }
  });
  return out;
}

// One-time prefill from a bundled prefill.json (for "personal" builds). Applies
// once per install — a flag guards it, so a console you later delete stays gone.
// An entry with registKeyB64 + rpKeyB64 becomes a ready-to-stream console; an
// entry with just host/account/type shows as unpaired, so you only enter the
// 8-digit link code once. Absent file (generic build) = no-op.
function applyPrefill() {
  if (localStorage.getItem('prefillApplied')) return;
  var done = function () { localStorage.setItem('prefillApplied', '1'); };
  fetch('prefill.json', { cache: 'no-store' })
    .then(function (r) { return (r && r.ok) ? r.json() : null; })
    .then(function (cfg) {
      if (!cfg) { done(); return; }
      var list = cfg.consoles || (cfg.host ? [cfg] : []);
      list.forEach(function (c) {
        if (!c.host) return;
        var entry = {
          host: String(c.host).trim(),
          ps5: !!c.ps5,
          accountB64: c.accountId || c.accountB64 || '',
          label: c.label || '',
          nickname: c.nickname || c.label || String(c.host).trim()
        };
        if (c.registKeyB64 && c.rpKeyB64) {
          entry.registKeyB64 = c.registKeyB64;
          entry.rpKeyB64 = c.rpKeyB64;
          if (c.target != null) entry.target = c.target;
        }
        upsertConsole(entry);
      });
      if (cfg.psnAccountId) localStorage.setItem(LOCAL_PAIRING_ACCOUNT_KEY, cfg.psnAccountId);
      if (cfg.psnToken && window.ChiakiPSN) window.ChiakiPSN.saveToken(cfg.psnToken);
      if (cfg.settings) {
        var s = loadStreamSettings();
        saveStreamSettings({
          resolution: cfg.settings.resolution != null ? cfg.settings.resolution : s.resolution,
          fps: cfg.settings.fps != null ? cfg.settings.fps : s.fps,
          bitrateLocal: cfg.settings.bitrateLocal != null ? cfg.settings.bitrateLocal :
            (cfg.settings.bitrateLocalPS5 != null ? cfg.settings.bitrateLocalPS5 :
              (cfg.settings.bitrateLocalPS4 != null ? cfg.settings.bitrateLocalPS4 : s.bitrateLocal)),
          bitrateRemote: cfg.settings.bitrateRemote != null ? cfg.settings.bitrateRemote :
            (cfg.settings.bitrateRemotePS5 != null ? cfg.settings.bitrateRemotePS5 :
              (cfg.settings.bitrateRemotePS4 != null ? cfg.settings.bitrateRemotePS4 : s.bitrateRemote)),
          playbackMode: cfg.settings.playbackMode || s.playbackMode,
          codec: cfg.settings.codec ||
            cfg.settings.codecLocalPS5 ||
            cfg.settings.codecRemotePS5 ||
            (cfg.settings.hdr != null ? (cfg.settings.hdr ? 'h265_hdr' : 'h265') : s.codec)
        });
      }
      done();
      renderConsoleList();
      if (typeof restartDiscovery === 'function') restartDiscovery();
    })
    .catch(function () { done(); });
}

// Decode chiaki's PSN Account ID (8-byte little-endian uint64, base64) to its
// decimal number. NOT the PSN username — that needs Sony's servers. No BigInt
// (older Tizen WebKit lacks it).
function accountIdDecimal(b64) {
  var bin;
  try { bin = atob(b64); } catch (e) { return null; }
  if (!bin || bin.length === 0) return null;
  var bytes = [];
  for (var i = 0; i < bin.length; i++) bytes.push(bin.charCodeAt(i) & 0xff);
  bytes.reverse(); // little-endian -> MSB first
  var dec = [0];
  for (var b = 0; b < bytes.length; b++) {
    var carry = bytes[b];
    for (var d = 0; d < dec.length; d++) {
      var val = dec[d] * 256 + carry;
      dec[d] = val % 10; carry = Math.floor(val / 10);
    }
    while (carry > 0) { dec.push(carry % 10); carry = Math.floor(carry / 10); }
  }
  return dec.reverse().join('');
}
function loadStreamSettings() {
  var res = parseInt(localStorage.getItem('streamResolution') || '3', 10);
  var fps = parseInt(localStorage.getItem('streamFps') || '30', 10);
  if (res !== 3 && res !== 4) res = 3;
  if (fps !== 30 && fps !== 60) fps = 30;
  var hdr = localStorage.getItem('streamHdr') === '1';
  var legacyPs5Codec = hdr ? 'h265_hdr' : 'h265';
  var localBitrate = loadBitrateSetting('streamBitrateLocal');
  if (!localStorage.getItem('streamBitrateLocal'))
    localBitrate = loadBitrateSetting('streamBitrateLocalPS5') ||
      loadBitrateSetting('streamBitrateLocalPS4');
  var remoteBitrate = loadBitrateSetting('streamBitrateRemote');
  if (!localStorage.getItem('streamBitrateRemote'))
    remoteBitrate = loadBitrateSetting('streamBitrateRemotePS5') ||
      loadBitrateSetting('streamBitrateRemotePS4');
  var codec = loadCodecSetting('streamCodec', '', true);
  if (!codec)
    codec = loadCodecSetting('streamCodecLocalPS5',
      localStorage.getItem('streamCodecRemotePS5') || legacyPs5Codec, true);
  return {
    resolution: res,
    fps: fps,
    hdr: hdr,
    bitrateLocal: localBitrate,
    bitrateRemote: remoteBitrate,
    codec: codec,
    playbackMode: localStorage.getItem('streamPlaybackMode') === 'tizen9' ? 'tizen9' : 'tizen8'
  };
}
function saveStreamSettings(settings) {
  localStorage.setItem('streamResolution', String(settings.resolution));
  localStorage.setItem('streamFps', String(settings.fps));
  var codec = normalizeCodecSetting(settings.codec, true);
  localStorage.setItem('streamHdr', codec === 'h265_hdr' ? '1' : '0');
  localStorage.setItem('streamBitrateLocal', String(settings.bitrateLocal || 0));
  localStorage.setItem('streamBitrateRemote', String(settings.bitrateRemote || 0));
  localStorage.setItem('streamPlaybackMode', settings.playbackMode === 'tizen9' ? 'tizen9' : 'tizen8');
  localStorage.setItem('streamCodec', codec);
  localStorage.setItem('streamCodecPS4', 'h264');
  localStorage.setItem('streamCodecLocalPS5', codec);
  localStorage.setItem('streamCodecRemotePS5', codec);
}

var TV_BACKUP_ROOT = 'documents';
var TV_BACKUP_DIR = 'ChiakiTizen';
var TV_BACKUP_FILE = 'remote-play-state.json';
var persistentBackupTimer = null;
var persistentBackupStatus = 'not checked';
var persistentBackupLastError = '';
var persistentBackupRestored = false;

var PERSISTENT_BACKUP_KEYS = [
  'consoles',
  LOCAL_PAIRING_ACCOUNT_KEY,
  'psnProfiles',
  'psnActiveProfileId',
  'psnOAuthToken',
  'psnRefreshToken',
  'psnTokenExpiresAt',
  'psnRemoteAccountId',
  'psnRemoteAccountIdDecimal',
  'psnRemoteOnlineId'
];

function setPersistentBackupStatus(status, err) {
  persistentBackupStatus = status;
  persistentBackupLastError = err && (err.name || err.message || String(err)) || '';
  if (window.__ctReport)
    window.__ctReport('storage', 'persistent backup ' + status +
      (persistentBackupLastError ? ': ' + persistentBackupLastError : ''));
}

// The extra backup of saved data to TV storage (tizen.filesystem, only used
// to survive an uninstall/reinstall) crashes the whole app on some TVs: on-TV
// crash logs end at "backup: write begin" right after the first pairing and
// shortly after launch. Normal saving (localStorage) is unaffected, so the
// filesystem backup is disabled.
var PERSISTENT_BACKUP_ENABLED = false;
function persistentBackupAvailable() {
  return PERSISTENT_BACKUP_ENABLED && !!(window.tizen && tizen.filesystem);
}

function hasLocalIdentityState() {
  return !!(
    localStorage.getItem('consoles') ||
    localStorage.getItem(LOCAL_PAIRING_ACCOUNT_KEY) ||
    localStorage.getItem('psnProfiles') ||
    localStorage.getItem('psnOAuthToken') ||
    localStorage.getItem('psnRefreshToken')
  );
}

function buildPersistentBackupState() {
  var values = {};
  PERSISTENT_BACKUP_KEYS.forEach(function(key) {
    var value = localStorage.getItem(key);
    if (value != null) values[key] = value;
  });
  return {
    version: 1,
    app: 'chiaki-tizen',
    savedAt: new Date().toISOString(),
    localStorage: values
  };
}

function applyPersistentBackupState(data) {
  if (!data || data.app !== 'chiaki-tizen' || !data.localStorage)
    return false;
  PERSISTENT_BACKUP_KEYS.forEach(function(key) {
    if (Object.prototype.hasOwnProperty.call(data.localStorage, key))
      localStorage.setItem(key, String(data.localStorage[key]));
  });
  return true;
}

function resolvePersistentBackupDir(mode, ok, fail) {
  if (!persistentBackupAvailable()) {
    setPersistentBackupStatus('unavailable');
    if (fail) fail(new Error('Tizen filesystem unavailable'));
    return;
  }
  try {
    tizen.filesystem.resolve(TV_BACKUP_ROOT, function(root) {
      try {
        root.resolve(TV_BACKUP_DIR, ok, function() {
          if (mode === 'r') {
            if (fail) fail(new Error('backup directory missing'));
            return;
          }
          if (window.__ctReport) window.__ctReport('ui', 'backup: createDirectory');
          try { ok(root.createDirectory(TV_BACKUP_DIR)); }
          catch (err) { if (fail) fail(err); }
        }, mode);
      } catch (err) {
        if (fail) fail(err);
      }
    }, function(err) {
      if (fail) fail(err);
    }, mode);
  } catch (err) {
    if (fail) fail(err);
  }
}

function writePersistentBackup() {
  if (window.__ctReport) window.__ctReport('ui', 'backup: write begin');
  if (persistentBackupTimer) {
    clearTimeout(persistentBackupTimer);
    persistentBackupTimer = null;
  }
  if (!persistentBackupAvailable()) {
    setPersistentBackupStatus('unavailable');
    return;
  }
  var text;
  try {
    text = JSON.stringify(buildPersistentBackupState());
  } catch (err) {
    setPersistentBackupStatus('serialize failed', err);
    return;
  }
  resolvePersistentBackupDir('rw', function(dir) {
    function writeFile(file) {
      try {
        if (window.__ctReport) window.__ctReport('ui', 'backup: openStream');
        file.openStream('w', function(stream) {
          try {
            stream.write(text);
            stream.close();
            if (window.__ctReport) window.__ctReport('ui', 'backup: written');
            setPersistentBackupStatus('saved');
          } catch (err) {
            try { stream.close(); } catch (e) {}
            setPersistentBackupStatus('write failed', err);
          }
        }, function(err) {
          setPersistentBackupStatus('open failed', err);
        }, 'UTF-8');
      } catch (err) {
        setPersistentBackupStatus('write failed', err);
      }
    }
    try {
      dir.resolve(TV_BACKUP_FILE, writeFile, function() {
        if (window.__ctReport) window.__ctReport('ui', 'backup: createFile');
        try { writeFile(dir.createFile(TV_BACKUP_FILE)); }
        catch (err) { setPersistentBackupStatus('create failed', err); }
      }, 'rw');
    } catch (err) {
      setPersistentBackupStatus('resolve file failed', err);
    }
  }, function(err) {
    setPersistentBackupStatus('directory failed', err);
  });
}

function schedulePersistentBackup() {
  if (!persistentBackupAvailable()) return;
  if (persistentBackupTimer) clearTimeout(persistentBackupTimer);
  persistentBackupTimer = setTimeout(writePersistentBackup, 800);
}

function deletePersistentBackup(done) {
  if (persistentBackupTimer) {
    clearTimeout(persistentBackupTimer);
    persistentBackupTimer = null;
  }
  if (!persistentBackupAvailable()) {
    setPersistentBackupStatus('unavailable');
    if (done) done(false);
    return;
  }
  resolvePersistentBackupDir('rw', function(dir) {
    try {
      dir.resolve(TV_BACKUP_FILE, function(file) {
        try {
          dir.deleteFile(file.fullPath, function() {
            setPersistentBackupStatus('deleted');
            if (done) done(true);
          }, function(err) {
            setPersistentBackupStatus('delete failed', err);
            writePersistentBackup();
            if (done) done(false);
          });
        } catch (err) {
          setPersistentBackupStatus('delete failed', err);
          writePersistentBackup();
          if (done) done(false);
        }
      }, function() {
        setPersistentBackupStatus('no backup file');
        if (done) done(true);
      }, 'rw');
    } catch (err) {
      setPersistentBackupStatus('delete failed', err);
      if (done) done(false);
    }
  }, function(err) {
    setPersistentBackupStatus('directory failed', err);
    if (done) done(false);
  });
}

function restorePersistentBackup(done) {
  if (hasLocalIdentityState()) {
    setPersistentBackupStatus('local state present');
    if (done) done(false);
    return;
  }
  if (!persistentBackupAvailable()) {
    setPersistentBackupStatus('unavailable');
    if (done) done(false);
    return;
  }

  var completed = false;
  var timeout = setTimeout(function() {
    if (completed) return;
    completed = true;
    setPersistentBackupStatus('restore timed out');
    if (done) done(false);
  }, 2500);
  function finish(restored) {
    if (completed) return;
    completed = true;
    clearTimeout(timeout);
    if (done) done(!!restored);
  }

  resolvePersistentBackupDir('r', function(dir) {
    try {
      dir.resolve(TV_BACKUP_FILE, function(file) {
        try {
          file.openStream('r', function(stream) {
            try {
              var text = stream.read(file.fileSize || 0);
              stream.close();
              var data = JSON.parse(text || '{}');
              persistentBackupRestored = applyPersistentBackupState(data);
              setPersistentBackupStatus(persistentBackupRestored ? 'restored' : 'ignored');
              finish(persistentBackupRestored);
            } catch (err) {
              try { stream.close(); } catch (e) {}
              setPersistentBackupStatus('restore failed', err);
              finish(false);
            }
          }, function(err) {
            setPersistentBackupStatus('open failed', err);
            finish(false);
          }, 'UTF-8');
        } catch (err) {
          setPersistentBackupStatus('restore failed', err);
          finish(false);
        }
      }, function() {
        setPersistentBackupStatus('no backup file');
        finish(false);
      }, 'r');
    } catch (err) {
      setPersistentBackupStatus('restore failed', err);
      finish(false);
    }
  }, function(err) {
    setPersistentBackupStatus('directory missing', err);
    finish(false);
  });
}

window.ChiakiTizenBackup = {
  schedule: schedulePersistentBackup,
  write: writePersistentBackup,
  remove: deletePersistentBackup,
  restore: restorePersistentBackup,
  status: function() {
    return {
      status: persistentBackupStatus,
      error: persistentBackupLastError,
      restored: persistentBackupRestored,
      path: TV_BACKUP_ROOT + '/' + TV_BACKUP_DIR + '/' + TV_BACKUP_FILE
    };
  }
};

function loadBitrateSetting(key) {
  var kbps = parseInt(localStorage.getItem(key) || '0', 10);
  if (!isFinite(kbps) || kbps < 0) return 0;
  if (kbps > 50000) kbps = 50000;
  return Math.round(kbps / 1000) * 1000;
}

function normalizeCodecSetting(codec, ps5) {
  codec = String(codec || '').toLowerCase();
  if (!ps5) return 'h264';
  return (codec === 'h264' || codec === 'h265' || codec === 'h265_hdr') ? codec : 'h265';
}

function loadCodecSetting(key, fallback, ps5) {
  var stored = localStorage.getItem(key);
  if (!stored && !fallback) return '';
  return normalizeCodecSetting(stored || fallback, ps5);
}

function codecValue(codec, ps5) {
  codec = normalizeCodecSetting(codec, ps5);
  if (codec === 'h265_hdr') return CODEC_H265_HDR;
  if (codec === 'h265') return CODEC_H265;
  return CODEC_H264;
}

function streamVideoProfileFor(ps5, remote) {
  var s = loadStreamSettings();
  if (ps5) {
    return {
      bitrate: remote ? s.bitrateRemote : s.bitrateLocal,
      codec: codecValue(s.codec, true)
    };
  }
  return {
    bitrate: remote ? s.bitrateRemote : s.bitrateLocal,
    codec: CODEC_H264
  };
}

function hideSplash() {
  var splash = document.getElementById('app-splash');
  if (!splash || splash.classList.contains('hidden')) return;
  if (splashHideTimer) return;
  var elapsed = Date.now() - splashShownAt;
  var wait = Math.max(0, SPLASH_MIN_VISIBLE_MS - elapsed);
  splashHideTimer = setTimeout(function() {
    splash.classList.add('hidden');
    splashHideTimer = null;
  }, wait);
}

function setModuleStatus(text, failed) {
  state.moduleStatus = text || state.moduleStatus;
  if (failed) state.moduleFailed = true;
  // Only surface something on the splash for a genuine failure. Routine boot
  // chatter (preflight checks, xhr/instantiate progress, pthread pool
  // counts, etc.) still lands in #ct-debug-log (Blue key) for diagnostics,
  // but shouldn't flash under the title on every normal, successful boot.
  if (failed) {
    var splash = document.getElementById('app-splash');
    if (splash) {
      var el = splash.querySelector('.module-status');
      if (!el) {
        el = document.createElement('p');
        el.className = 'module-status';
        splash.appendChild(el);
      }
      el.textContent = state.moduleStatus;
    }
  }
  var status = document.getElementById('regist-status');
  if (status && state.screen === 'regist' && !state.moduleReady) {
    status.textContent = state.moduleStatus;
    status.className = failed ? 'status err' : 'status';
  }
}

function moduleWaitMessage() {
  if (state.moduleFailed)
    return state.moduleStatus;
  return state.moduleStatus || 'Chiaki is still starting. Try again in a moment.';
}

function diagnosticTrail() {
  if (!window.__ctDiagnostics || !window.__ctDiagnostics.length)
    return '';
  return window.__ctDiagnostics.join(' | ');
}

function setFailureStage(stage, reason) {
  state.lastFailureStage = stage || 'unknown';
  state.lastFailureReason = reason || '';
  reportDiag('stage', state.lastFailureStage +
    (state.lastFailureReason ? (' reason=' + state.lastFailureReason) : ''));
}

function resetStreamMilestones(label) {
  state.streamMilestones = {
    startedAt: nowMs(),
    label: label || '',
    connectedAt: 0,
    firstStatsAt: 0,
    quitAt: 0
  };
  state.streamIssues = [];
  state.streamSummary = null;
}

function markStreamMilestone(name) {
  if (!state.streamMilestones) state.streamMilestones = {};
  if (!state.streamMilestones[name])
    state.streamMilestones[name] = nowMs();
}

function rememberStreamIssue(issue) {
  state.streamIssues.push(issue || {});
  if (state.streamIssues.length > 12)
    state.streamIssues.shift();
}

function milestoneSummary() {
  var m = state.streamMilestones || {};
  var base = m.startedAt || 0;
  function delta(key) {
    return base && m[key] ? ((m[key] - base) + 'ms') : 'na';
  }
  return [
    'label=' + (m.label || 'none'),
    'started=' + (base ? new Date(base).toISOString() : 'na'),
    'connected=' + delta('connectedAt'),
    'firstVideo=' + delta('firstVideoAt'),
    'firstAudio=' + delta('firstAudioAt'),
    'firstStats=' + delta('firstStatsAt'),
    'quit=' + delta('quitAt')
  ].join(' ');
}

// ---------------------------------------------------------------------------
// WASM bridge
// ---------------------------------------------------------------------------
window.ChiakiTizen = {
  _onModuleReady: function() {
    if (C) return;
    C = {
      init: Module.cwrap('ct_init', 'number', []),
      discoveryStart: Module.cwrap('ct_discovery_start', 'number', ['string', 'string']),
      discoveryStop: Module.cwrap('ct_discovery_stop', null, []),
      wakeup: Module.cwrap('ct_wakeup', 'number', ['string', 'string', 'number']),
      registStart: Module.cwrap('ct_regist_start', 'number', ['string', 'number', 'string', 'number']),
      registStop: Module.cwrap('ct_regist_stop', null, []),
      autoRegistStartRemote: Module.cwrap('ct_auto_regist_start_remote', 'number',
        ['number', 'string', 'string', 'string', 'string', 'number', 'number', 'string', 'number', 'string']),
      // HDR-aware 7-arg entry point. The last param (hdr) was added after the
      // wasm was last rebuilt on some machines, so a matching 6-arg wrapper is
      // kept as a fallback — see sessionStart() below.
      sessionStart: Module.cwrap('ct_session_start', 'number',
        ['string', 'number', 'string', 'string', 'number', 'number', 'number', 'number', 'number']),
      sessionStartNoHdr: Module.cwrap('ct_session_start', 'number',
        ['string', 'number', 'string', 'string', 'number', 'number']),
      sessionStop: Module.cwrap('ct_session_stop', null, []),
      setLoginPin: Module.cwrap('ct_session_set_login_pin', null, ['string']),
      controllerState: Module.cwrap('ct_controller_state', null,
        ['number', 'number', 'number', 'number', 'number', 'number', 'number']),
      setPlaybackMode: Module.cwrap('ct_set_playback_mode', null, ['number']),
      releaseVideo: Module.cwrap('ct_release_video', null, []),
      debugLogTarget: Module.cwrap('ct_debug_log_target', null, ['string', 'number']),
      debugLog: Module.cwrap('ct_debug_log', null, ['string']),
      debugHeartbeat: Module.cwrap('ct_debug_heartbeat', null, []),
      compatProbe: Module.cwrap('ct_compat_probe', 'number', []),
      // PSN over-the-internet transport (see app/js/psn-signaling.js)
      sessionStartRemote: Module.cwrap('ct_session_start_remote', 'number',
        ['number', 'string', 'string', 'number', 'number', 'number',
         'number', 'number', 'number', 'number', 'string', 'number']),
      psnWsOpen: Module.cwrap('ct_psn_ws_open', 'number', ['string', 'string']),
      psnWsClose: Module.cwrap('ct_psn_ws_close', null, []),
      psnStunGather: Module.cwrap('ct_psn_stun_gather', 'number', ['string', 'string']),
      psnPunch: Module.cwrap('ct_psn_punch', 'number',
        ['string', 'number', 'string', 'string', 'number', 'number'])
    };

    // Freeze tracing: record entering/leaving each native call (except the
    // high-frequency ones) so a call that never returns is visible in the
    // saved crash log.
    var QUIET_CALLS = { controllerState: 1, debugLog: 1, debugHeartbeat: 1 };
    Object.keys(C).forEach(function(name) {
      if (QUIET_CALLS[name] || typeof C[name] !== 'function') return;
      var fn = C[name];
      C[name] = function() {
        if (window.__ctReport) window.__ctReport('mark', 'call ' + name);
        var r = fn.apply(null, arguments);
        if (window.__ctReport) window.__ctReport('mark', 'call ' + name + ' returned');
        return r;
      };
    });

    // Expose the transport to the PSN signaling module (fire-and-forget; the
    // results come back as psn* events routed in _onEvent below).
    window.ChiakiTizen.psnTransport = {
      wsOpen: function(token, fqdn) { return C.psnWsOpen(token, fqdn); },
      wsClose: function() { return C.psnWsClose(); },
      stunGather: function(host, port) { return C.psnStunGather(host, port || '3478'); },
      punch: function(candidatesCsv, portType, hashedLocalB64, hashedConsoleB64, sidLocal, sidConsole) {
        return C.psnPunch(candidatesCsv, portType | 0,
          hashedLocalB64 || '', hashedConsoleB64 || '', sidLocal | 0, sidConsole | 0);
      }
    };
    window.ChiakiTizen.sessionStartRemote = function(ps5, registKeyB64, rpKeyB64,
      res, fps, hdr, bitrate, codec, ctrlFd, dataFd, psIp, psCtrlPort) {
      C.setPlaybackMode(loadStreamSettings().playbackMode === 'tizen9' ? 1 : 0);
      return C.sessionStartRemote(ps5, registKeyB64, rpKeyB64, res, fps, hdr, bitrate, codec,
        ctrlFd, dataFd, psIp, psCtrlPort);
    };
    window.ChiakiTizen.autoRegistStartRemote = function(ps5, accountB64, data1B64,
      data2B64, customData1B64, ctrlFd, dataFd, psIp, psCtrlPort, localIp) {
      return C.autoRegistStartRemote(ps5, accountB64, data1B64, data2B64, customData1B64,
        ctrlFd, dataFd, psIp, psCtrlPort, localIp || '');
    };
    window.ChiakiTizen.loadStreamSettingsForRemote = function() {
      return loadStreamSettings();
    };
    // Deliberately NOT calling C.init() here: this fires from
    // Module.onRuntimeInitialized, which runs synchronously on the real
    // browser main thread, before PROXY_TO_PTHREAD has handed main() off to
    // a worker. Every ct_* entry point (see the threading-model comment atop
    // bridge.cc) is meant to run off the main thread; calling ct_init() from
    // here used to hang forever (likely inside mbedTLS's entropy/RNG
    // seeding in chiaki_lib_init(), which blocks in a way that's fine on a
    // real pthread worker but freezes Tizen's WebKit when run on the actual
    // main thread). wasm's own main() already calls ct_init() correctly on
    // the proxied worker and emits a "ready" event when it's done — see the
    // 'ready' case below.
  },

  _onEvent: function(jsonStr) {
    var ev;
    try { ev = JSON.parse(jsonStr); } catch (e) { return; }
    switch (ev.type) {
      case 'ready': onCoreReady(); break;
      case 'discoveryHosts': onDiscoveryHosts(ev.hosts || []); break;
      case 'registFinished': onRegistFinished(ev); break;
      case 'videoReleased':
        // Never while a (new) stream is starting or running.
        if (!state.streaming && state.screen !== 'stream') resetStreamVideo();
        break;
      case 'debugLogStatus':
        if (ev.ok === null)
          setDebugLogStatus('Starting (' + (ev.reason || '') + ')\u2026', false);
        else
          setDebugLogStatus(ev.ok ? ('Working: ' + (ev.reason || 'sent') + ' \u2014 check your computer.')
            : ('Failed: ' + (ev.reason || 'unknown')), !ev.ok);
        break;
      case 'autoRegistFinished':
        if (window.ChiakiPSN && window.ChiakiPSN.onTransportEvent)
          window.ChiakiPSN.onTransportEvent(ev);
        onAutoRegistFinished(ev);
        break;
      case 'connected': onStreamConnected(); break;
      case 'loginPinRequest': onLoginPinRequest(ev); break;
      case 'nickname':
        if (state.streaming && state.currentHost)
          upsertConsole({ host: state.currentHost, nickname: ev.nickname });
        break;
      case 'quit':
        if (state.autoRegistActive) {
          if (window.ChiakiPSN && window.ChiakiPSN.onTransportEvent)
            window.ChiakiPSN.onTransportEvent(ev);
          if (ev && ev.isError)
            onAutoRegistFinished({ success: false, error: ev.reason || 'registration session failed' });
          break;
        }
        onStreamQuit(ev);
        break;
      case 'rumble': onRumble(ev.left, ev.right); break;
      case 'streamStats':
        markStreamMilestone('firstStatsAt');
        state.lastStats = { kbps: ev.kbps, fps: ev.fps, width: ev.width,
                            height: ev.height, hdr: ev.hdr };
        if (state.hudOpen) populateHud();
        if (state.bitrateOverlayOpen) updateBitrateOverlay();
        break;
      case 'streamMilestone':
        if (ev.name === 'firstVideo') markStreamMilestone('firstVideoAt');
        else if (ev.name === 'firstAudio') markStreamMilestone('firstAudioAt');
        break;
      case 'streamIssue':
        rememberStreamIssue(ev);
        break;
      case 'streamSummary':
        state.streamSummary = ev;
        break;
      case 'compatProbe':
        state.compatProbe = ev;
        state.socketProbe = ev.socket || null;
        reportDiag('compat', 'emss=' + !!ev.emss + ' ultraLow=' + !!ev.ultraLow +
          ' socket=' + (state.socketProbe && state.socketProbe.ok ? 'ok' : 'failed'));
        break;
      // PSN over-the-internet transport events -> the signaling module
      case 'psnWsOpen':
      case 'psnWsClosed':
      case 'psnNotification':
      case 'psnStun':
        if (ev.type === 'psnStun') onNatProbeStun(ev);
        if (window.ChiakiPSN && window.ChiakiPSN.onTransportEvent)
          window.ChiakiPSN.onTransportEvent(ev);
        break;
      case 'psnPunch':
        if (window.ChiakiPSN && window.ChiakiPSN.onTransportEvent)
          window.ChiakiPSN.onTransportEvent(ev);
        break;
    }
  },

  _onModuleLoadFailed: function() {
    setFailureStage('module-load', 'wasm loader script failed');
    setModuleStatus('Chiaki core script failed to load.', true);
    document.getElementById('console-list').innerHTML =
      '<p class="empty-hint">' + escapeHtml(state.moduleStatus) + '</p>';
    hideSplash();
  },

  _onModuleStatus: function(text) {
    text = String(text);
    // Only real runtime failures count. Our own [stage]/diagnostic lines and
    // informational chiaki logs (e.g. "Discovery failed to bind port 9304,
    // trying one higher") must not: recording them as a failure produced a
    // new "[stage] ..." status line containing "failed", which was recorded
    // again, endlessly, with an ever-growing string until the app ran out of
    // memory and was killed (the crash when waking the console).
    var ownLine = /\[(stage|mark|ui|key|route|trace)\]/.test(text);
    var infoLog = /\[chiaki:[IVD]\]/.test(text);
    var failed = !ownLine && !infoLog &&
      /failed|abort|bad memory|exception|^\[error\]|^\[promise\]/i.test(text);
    if (failed && !this._inFailure) {
      this._inFailure = true;
      try { setFailureStage('module-runtime', text.slice(0, 300)); }
      finally { this._inFailure = false; }
    }
    setModuleStatus(text, failed);
  }
};

// Freeze tracing: bracket each event handler (except chatty ones). If the UI
// freezes inside a handler, the saved log ends with its "start" marker.
(function() {
  var orig = window.ChiakiTizen._onEvent;
  var QUIET = { streamStats: 1, log: 1, psnNotification: 1, streamMilestone: 1 };
  window.ChiakiTizen._onEvent = function(jsonStr) {
    var m = /"type":"([^"]+)"/.exec(jsonStr || '');
    var t = m ? m[1] : '?';
    var trace = !QUIET[t] && window.__ctReport;
    if (trace) window.__ctReport('mark', 'event ' + t + ' start');
    try {
      return orig.call(window.ChiakiTizen, jsonStr);
    } catch (e) {
      if (window.__ctReport) window.__ctReport('error', 'event ' + t + ' threw: ' + (e && e.message));
      throw e;
    } finally {
      if (trace) window.__ctReport('mark', 'event ' + t + ' end');
    }
  };
})();

if (window.__ctModuleStatusQueue) {
  window.__ctModuleStatusQueue.forEach(function(t) { window.ChiakiTizen._onModuleStatus(t); });
  window.__ctModuleStatusQueue = [];
}

// Fired by the 'ready' event that wasm's main() emits once ct_init() has
// completed on the proxied pthread worker (see _onModuleReady above).
function onCoreReady() {
  if (state.moduleReady) return;
  state.moduleReady = true;
  state.moduleFailed = false;
  state.lastFailureStage = 'none';
  state.lastFailureReason = '';
  setModuleStatus('Chiaki core ready', false);
  initNetworkDebugLog();
  // Discovery is a UDP broadcast; global 255.255.255.255 is often dropped on
  // TVs/APs, so prefer the TV's subnet-directed broadcast (x.y.z.255). Saved
  // consoles are also pinged directly (unicast) so their status works even if
  // broadcast is filtered.
  computeBroadcastAddr(function(bcast) {
    state.broadcastAddr = bcast;
    startDiscovery();
    scheduleDiscoveryWatchdog();
    // (The startup compatibility probe was removed: on this TV it crashed a
    // background thread with "memory access out of bounds" on every launch,
    // leaving the module in a damaged state.)
  });
  renderConsoleList();
  startNatProbe(false);
  hideSplash();
}

function savedHostsCsv() {
  var seen = {}, ips = [];
  loadConsoles().forEach(function(c) {
    if (c.host && !seen[c.host]) { seen[c.host] = true; ips.push(c.host); }
  });
  return ips.join(',');
}
function startDiscovery() {
  if (!C) return;
  var bcast = state.broadcastAddr || '255.255.255.255';
  var hosts = savedHostsCsv();
  if (!state.discoveryStartedAt) state.discoveryStartedAt = Date.now();
  if (window.__ctReport)
    window.__ctReport('discovery', 'broadcast ' + bcast + ' + ' +
      (hosts ? hosts.split(',').length : 0) + ' unicast');
  C.discoveryStart(bcast, hosts);
}
// If nothing has answered shortly after start, restart discovery a couple of
// times (Wi-Fi may still be settling right after the TV wakes / app launch).
function scheduleDiscoveryWatchdog() {
  var attempts = 0;
  (function check() {
    setTimeout(function() {
      if (Object.keys(state.discovered).length || attempts >= 2) return;
      attempts++;
      if (window.__ctReport) window.__ctReport('discovery', 'no replies yet; restarting (attempt ' + attempts + ')');
      computeBroadcastAddr(function(bcast) {
        state.broadcastAddr = bcast;
        restartDiscovery();
        check();
      });
    }, 8000);
  })();
}

// ---------------------------------------------------------------------------
// Network debug log: streams every log line to tools/debug_log_receiver.py on
// the user's computer (UDP port 9999). Sent from a native thread, so it keeps
// working even if this UI thread freezes.
// ---------------------------------------------------------------------------
var DEBUG_LOG_PORT = 9999;
var DEBUG_LOG_KEY = 'debugLogTarget';

function startNetworkDebugLog(ip) {
  ip = String(ip || '').trim();
  if (!C || !C.debugLogTarget) return;
  if (!ip) {
    window.__ctRemoteLog = traceLine;
    C.debugLogTarget('', 0);
    setDebugLogStatus('Off.', false);
    return;
  }
  if (!/^\d{1,3}(\.\d{1,3}){3}$/.test(ip)) {
    setDebugLogStatus('Enter your computer\u2019s IP address, e.g. 192.168.1.20', true);
    return;
  }
  C.debugLogTarget(ip, DEBUG_LOG_PORT);
  window.__ctRemoteLog = traceLine;
  // Send what was logged before this point too (boot, discovery, etc.).
  var backlog = (window.__ctDiagnostics || []).slice(-300);
  C.debugLog('---- backlog (' + backlog.length + ' lines) ----');
  backlog.forEach(function(l) { C.debugLog(String(l).slice(0, 1300)); });
  C.debugLog('---- live ----');
  if (window.__ctBuildInfo)
    C.debugLog('build ' + JSON.stringify(window.__ctBuildInfo));
  C.debugLog('userAgent ' + navigator.userAgent);
  setDebugLogStatus('Sending to ' + ip + ':' + DEBUG_LOG_PORT + '\u2026', false);
}

function setDebugLogStatus(text, isErr) {
  var el = document.getElementById('debug-log-target-status');
  if (!el) return;
  el.textContent = text;
  el.className = 'status ' + (isErr ? 'err' : 'ok');
}

// Every JS log line also goes into the native trace (which is saved to
// IndexedDB by a background thread, independent of this UI thread). Native
// chiaki/emss lines are already in it, so they're skipped here.
// Calls into wasm are deferred to a microtask: this can be reached from code
// running inside Emscripten's proxied-call processing (see index.html).
var traceQueue = [], traceScheduled = false;
function traceLine(line) {
  line = String(line);
  if (/\[(chiaki:|emss\])/.test(line)) return;
  traceQueue.push(line.slice(0, 190));
  if (traceQueue.length > 400) traceQueue.splice(0, traceQueue.length - 400);
  if (traceScheduled) return;
  traceScheduled = true;
  Promise.resolve().then(function() {
    traceScheduled = false;
    var lines = traceQueue;
    traceQueue = [];
    for (var i = 0; i < lines.length; i++) C.debugLog(lines[i]);
  });
}

function initNetworkDebugLog() {
  window.__ctRemoteLog = traceLine;
  setInterval(function() { if (C && C.debugHeartbeat) C.debugHeartbeat(); }, 500);
  var saved = localStorage.getItem(DEBUG_LOG_KEY) || '';
  var input = document.getElementById('setting-debug-log-target');
  if (input) input.value = saved;
  if (saved) startNetworkDebugLog(saved);
}

// Re-run discovery after the saved list changes so new consoles get polled
// (and removed ones stop). Stop then start are queued in order on the worker.
function restartDiscovery() {
  if (!C || !state.moduleReady) return;
  C.discoveryStop();
  startDiscovery();
}

// Determine the subnet-directed broadcast from the TV's IPv4 (Wi-Fi or wired)
// via tizen.systeminfo; fall back to the global broadcast. Assumes a /24, which
// covers virtually all home networks. Async because systeminfo is callback-based.
function computeBroadcastAddr(cb) {
  var fallback = '255.255.255.255';
  if (!(window.tizen && tizen.systeminfo && tizen.systeminfo.getPropertyValue)) {
    cb(fallback); return;
  }
  var nets = ['WIFI_NETWORK', 'ETHERNET_NETWORK'];
  var i = 0;
  (function tryNext() {
    if (i >= nets.length) { cb(fallback); return; }
    var key = nets[i++];
    try {
      tizen.systeminfo.getPropertyValue(key, function(info) {
        var ip = info && info.ipAddress;
        if (ip && /^\d{1,3}(\.\d{1,3}){3}$/.test(ip) && ip !== '0.0.0.0') {
          state.tvIp = ip;
          var p = ip.split('.'); p[3] = '255';
          cb(p.join('.'));
        } else { tryNext(); }
      }, function() { tryNext(); });
    } catch (e) { tryNext(); }
  })();
}

// ---------------------------------------------------------------------------
// Screens & focus (D-pad navigation)
// ---------------------------------------------------------------------------
// Themed stream overlay. mode: 'loading' | 'leaving' | 'error'.
function setStreamOverlay(mode, status, hint, consoleName) {
  var ov = document.getElementById('stream-overlay');
  if (!ov) return;
  ov.classList.remove('hidden', 'error', 'leaving', 'loading');
  ov.classList.add(mode);
  document.getElementById('stream-status').textContent = status || '';
  var hintEl = document.getElementById('stream-hint');
  if (hintEl) hintEl.textContent = hint || '';
  var nameEl = document.getElementById('stream-console-name');
  if (nameEl && consoleName !== undefined) nameEl.textContent = consoleName || '';
  var typeEl = document.getElementById('stream-console-type');
  if (typeEl && consoleName !== undefined) typeEl.textContent = state.overlayConsoleType || '';
  if (mode !== 'error') clearOverlayLog();
}

// Friendly name for a saved console entry (nickname / discovered name / type).
function streamConsoleName(entry) {
  state.overlayConsoleType = entry ? (entry.ps5 ? 'PS5' : 'PS4') : '';
  if (!entry) return '';
  var d = state.discovered[entry.host];
  try { return consoleDisplayName(entry.host, d, [entry]) || ''; }
  catch (e) { return entry.nickname || (entry.ps5 ? 'PS5' : 'PS4'); }
}

// Fully release the <video> element the stream used. In the low-latency
// playback modes the TV keeps its hardware video layer — showing black plus
// the last stream screen — on top of the UI until the element is released, so
// the console list was drawn underneath but couldn't be seen.
function resetStreamVideo() {
  var old = document.getElementById('stream-video');
  if (!old || !old.parentNode) return;
  if (window.__ctReport) window.__ctReport('ui', 'resetStreamVideo');
  try { old.pause(); } catch (e) {}
  // Detach the stream source (releases the hardware video layer)...
  try { old.removeAttribute('src'); old.load(); } catch (e) {}
  // ...and swap in a brand-new element, so the next stream starts exactly like
  // a fresh app launch. Reusing the reset element left the next stream black
  // even though it decoded and reported "playing". Safe now: every stream
  // creates its own player bound to whatever element exists at that moment,
  // and old players are retired (never touched or destroyed).
  var fresh = document.createElement('video');
  fresh.id = 'stream-video';
  fresh.autoplay = true;
  for (var i = 0; i < old.attributes.length; i++) {
    var a = old.attributes[i];
    if (a.name !== 'src' && a.name !== 'id') fresh.setAttribute(a.name, a.value);
  }
  old.parentNode.replaceChild(fresh, old);
}

function show(screenId) {
  if (state.screen === 'stream' && screenId !== 'stream') {
    // Ask the native side to release the player; the <video> element is only
    // cleared/replaced once it confirms ("videoReleased"). Touching it while
    // the native player still referenced it crashed the next connection.
    if (C && C.releaseVideo) C.releaseVideo();
  }
  document.querySelectorAll('.screen').forEach(function(s) {
    s.classList.remove('active');
  });
  document.getElementById('screen-' + screenId).classList.add('active');
  state.screen = screenId;
  clearOverlayLog();
  var first = document.querySelector('#screen-' + screenId + ' [data-nav], #screen-' + screenId + ' .console-card');
  if (first) first.focus();
}

function focusables() {
  return Array.prototype.slice.call(document.querySelectorAll(
    '#screen-' + state.screen + ' .active [data-nav], ' +
    '#screen-' + state.screen + ' [data-nav], ' +
    '#screen-' + state.screen + ' .console-card'
  )).filter(function(el) { return el.offsetParent !== null; });
}

function moveFocus(delta) {
  var els = focusables();
  if (!els.length) return;
  var i = els.indexOf(document.activeElement);
  var next = i < 0 ? 0 : Math.min(els.length - 1, Math.max(0, i + delta));
  els[next].focus();
}

function focusById(id) {
  var el = document.getElementById(id);
  if (!el || el.offsetParent === null) return false;
  el.focus();
  return true;
}

function handleSettingsDirectionalFocus(code) {
  if (state.screen !== 'settings') return false;
  var el = document.activeElement;
  if (!el) return false;

  if (code === KEY.UP) {
    if (el.id === 'setting-resolution-button')
      return focusById('btn-settings-video-tab');
    if (el.id === 'setting-psn-redirect')
      return focusById('btn-settings-psn-tab');
  }

  if (code === KEY.DOWN) {
    if (el.id === 'btn-settings-video-tab')
      return focusById('setting-resolution-button');
    if (el.id === 'btn-settings-psn-tab')
      return focusById('setting-psn-redirect');
  }

  if (code === KEY.RIGHT && el.id === 'btn-settings-video-tab')
    return focusById('btn-settings-psn-tab');

  if (code === KEY.LEFT && el.id === 'btn-settings-psn-tab')
    return focusById('btn-settings-video-tab');

  return false;
}

var openTvSelectId = null;

function tvSelectButton(id) {
  return document.querySelector('[data-select-for="' + cssEscape(id) + '"]');
}

function tvSelectMenu(id) {
  return document.getElementById(id + '-menu');
}

function syncTvSelect(id) {
  var select = document.getElementById(id);
  var button = tvSelectButton(id);
  var menu = tvSelectMenu(id);
  if (!select || !button) return;
  var opt = select.options[select.selectedIndex];
  button.textContent = opt ? opt.text : '';
  if (menu) {
    Array.prototype.forEach.call(menu.querySelectorAll('.tv-select-option'), function(btn) {
      btn.classList.toggle('selected', btn.dataset.value === select.value);
    });
  }
}

function syncAllTvSelects() {
  Array.prototype.forEach.call(document.querySelectorAll('.native-select-source'), function(select) {
    syncTvSelect(select.id);
  });
}

function populateTvSelectMenu(select) {
  var menu = tvSelectMenu(select.id);
  if (!menu) return;
  menu.innerHTML = '';
  Array.prototype.forEach.call(select.options, function(opt) {
    var item = document.createElement('button');
    item.type = 'button';
    item.className = 'tv-select-option';
    item.dataset.value = opt.value;
    item.setAttribute('data-nav', '');
    item.textContent = opt.text;
    item.addEventListener('click', function() {
      select.value = opt.value;
      syncTvSelect(select.id);
      if (typeof Event === 'function')
        select.dispatchEvent(new Event('change'));
      closeTvSelect(true);
    });
    menu.appendChild(item);
  });
}

function rebuildTvSelect(id) {
  var select = document.getElementById(id);
  if (!select) return;
  populateTvSelectMenu(select);
  syncTvSelect(id);
}

function closeTvSelect(focusButton) {
  if (!openTvSelectId) return;
  var button = tvSelectButton(openTvSelectId);
  var menu = tvSelectMenu(openTvSelectId);
  if (button) button.classList.remove('open');
  if (menu) menu.classList.add('hidden');
  var id = openTvSelectId;
  openTvSelectId = null;
  if (focusButton && button)
    button.focus();
  syncTvSelect(id);
}

function openTvSelect(id) {
  closeTvSelect(false);
  var button = tvSelectButton(id);
  var menu = tvSelectMenu(id);
  if (!button || !menu) return;
  openTvSelectId = id;
  button.classList.add('open');
  menu.classList.remove('hidden');
  syncTvSelect(id);
  var selected = menu.querySelector('.tv-select-option.selected') || menu.querySelector('.tv-select-option');
  if (selected) selected.focus();
}

function toggleTvSelect(id) {
  if (openTvSelectId === id) closeTvSelect(true);
  else openTvSelect(id);
}

function initBitrateOptions() {
  Array.prototype.forEach.call(document.querySelectorAll('.bitrate-select'), function(select) {
    if (select.options.length) return;
    var auto = document.createElement('option');
    auto.value = '0';
    auto.text = 'Auto';
    select.appendChild(auto);
    for (var mbps = 1; mbps <= 50; mbps++) {
      var opt = document.createElement('option');
      opt.value = String(mbps * 1000);
      opt.text = mbps + ' Mbps';
      select.appendChild(opt);
    }
  });
}

function initTvSelects() {
  initBitrateOptions();
  Array.prototype.forEach.call(document.querySelectorAll('.native-select-source'), function(select) {
    var button = tvSelectButton(select.id);
    var menu = tvSelectMenu(select.id);
    if (!button || !menu) return;
    populateTvSelectMenu(select);
    button.addEventListener('click', function() {
      toggleTvSelect(select.id);
    });
    syncTvSelect(select.id);
  });
}

// The card currently in focus, whether the card itself, a profile row, or its
// delete button.
function focusedConsoleCard() {
  var el = document.activeElement;
  if (!el) return null;
  if (el.classList.contains('console-card')) return el;
  if (el.classList.contains('console-user-row')) return el.closest('.console-card');
  if (el.classList.contains('cc-del')) return el.closest('.console-card');
  return null;
}
// If a delete button is focused, move focus back to its card first (so
// up/down leaves the card row cleanly).
function focusCardIfOnDelete() {
  var el = document.activeElement;
  if (el && el.classList.contains('cc-del')) {
    var row = el.closest('.console-user-row');
    if (row) row.focus();
    else el.closest('.console-card').focus();
  }
}

function focusedConsoleTarget() {
  var el = document.activeElement;
  if (!el) return null;
  if (el.classList.contains('console-card') || el.classList.contains('console-user-row'))
    return el;
  if (el.classList.contains('cc-del'))
    return el.closest('.console-user-row') || el.closest('.console-card');
  return null;
}

// ---------------------------------------------------------------------------
// Console list
// ---------------------------------------------------------------------------
function onDiscoveryHosts(hosts) {
  hosts.forEach(function(h) { state.discovered[h.hostAddr] = h; });
  updateLocalNetworkChip();
  reconcileSavedConsoleAddresses();
  scheduleConsoleListRender();
}

function scheduleConsoleListRender() {
  if (state.screen !== 'consoles') return;
  if (state.consoleListRenderTimer) return;
  state.consoleListRenderTimer = setTimeout(function() {
    state.consoleListRenderTimer = null;
    renderConsoleList();
  }, 150);
}

function discoveredConsoleType(d) {
  var text = ((d && d.hostType) || '') + ' ' + ((d && d.hostName) || '');
  if (/ps5/i.test(text)) return 'ps5';
  if (/ps4/i.test(text)) return 'ps4';
  return null;
}

function discoveredOnlineState(host) {
  var d = state.discovered[host];
  return d && (d.state === 'ready' || d.state === 'standby');
}

function updateSavedDiscoveryMetadata(list) {
  var changed = false;
  list.forEach(function(c) {
    var d = state.discovered[c.host];
    if (!d) return;
    if (d.hostId && c.hostId !== d.hostId) {
      c.hostId = d.hostId;
      changed = true;
    }
    if (d.hostName && !c.discoveredName) {
      c.discoveredName = d.hostName;
      changed = true;
    }
  });
  return changed;
}

function migrateSavedHost(list, oldHost, newHost, d) {
  var changed = false;
  list.forEach(function(c) {
    if (c.host !== oldHost) return;
    c.host = newHost;
    c.id = consoleId(newHost, c.accountB64);
    if (d && d.hostId) c.hostId = d.hostId;
    if (d && d.hostName && !c.discoveredName) c.discoveredName = d.hostName;
    changed = true;
  });
  return changed;
}

function reconcileSavedConsoleAddresses() {
  var saved = loadConsoles();
  if (!saved.length) return;

  var changed = updateSavedDiscoveryMetadata(saved);
  var savedHosts = {};
  saved.forEach(function(c) { if (c.host) savedHosts[c.host] = true; });

  // Strong match: once we have stored a discovery hostId, follow it across
  // DHCP changes. All profiles for the old address move together.
  Object.keys(state.discovered).forEach(function(host) {
    if (savedHosts[host]) return;
    var d = state.discovered[host];
    if (!d || !d.hostId || !discoveredOnlineState(host)) return;
    var oldHosts = {};
    saved.forEach(function(c) {
      if (c.hostId === d.hostId && c.host !== host)
        oldHosts[c.host] = true;
    });
    Object.keys(oldHosts).forEach(function(oldHost) {
      if (migrateSavedHost(saved, oldHost, host, d)) {
        changed = true;
        if (window.__ctReport)
          window.__ctReport('discovery', 'updated saved console address ' +
            oldHost + ' -> ' + host + ' by hostId');
      }
    });
  });

  savedHosts = {};
  saved.forEach(function(c) { if (c.host) savedHosts[c.host] = true; });

  // Fallback for existing installs that never stored hostId: if exactly one
  // unsaved online console of a type appears and exactly one offline paired
  // saved address of that same type exists, treat it as DHCP reassignment.
  ['ps5', 'ps4'].forEach(function(type) {
    var candidates = [];
    Object.keys(state.discovered).forEach(function(host) {
      if (savedHosts[host] || !discoveredOnlineState(host)) return;
      var d = state.discovered[host];
      if (discoveredConsoleType(d) === type)
        candidates.push({ host: host, discovery: d });
    });
    if (candidates.length !== 1) return;

    var oldHosts = {};
    saved.forEach(function(c) {
      if (!c.registKeyB64 || !c.rpKeyB64) return;
      if ((type === 'ps5') !== !!c.ps5) return;
      if (discoveredOnlineState(c.host)) return;
      oldHosts[c.host] = true;
    });
    var oldHostList = Object.keys(oldHosts);
    if (oldHostList.length !== 1) return;

    var candidate = candidates[0];
    if (migrateSavedHost(saved, oldHostList[0], candidate.host, candidate.discovery)) {
      changed = true;
      if (window.__ctReport)
        window.__ctReport('discovery', 'updated saved console address ' +
          oldHostList[0] + ' -> ' + candidate.host + ' by single-candidate match');
    }
  });

  if (changed)
    saveConsoles(dedupeConsoles(saved));
}

function profileDisplayName(c) {
  return c.label || (c.accountB64 ? ('ID ' + accountIdDecimal(c.accountB64)) : 'Unlabeled user');
}

function consoleDisplayName(host, d, profiles) {
  if (d && d.hostName) return d.hostName;
  for (var i = 0; i < profiles.length; i++) {
    if (profiles[i].discoveredName) return profiles[i].discoveredName;
  }
  for (var j = 0; j < profiles.length; j++) {
    if (profiles[j].nickname) return profiles[j].nickname;
  }
  return host;
}

function consoleGroupKey(c) {
  return c.hostId || c.host || entryId(c);
}

function renderConsoleList() {
  updateLocalNetworkChip();
  updatePsnStatusChip();
  var listEl = document.getElementById('console-list');
  var saved = loadConsoles();
  var savedHosts = {};
  var entries = [];
  var groupsByKey = {};
  var groupOrder = [];

  saved.forEach(function(c) {
    var key = consoleGroupKey(c);
    var group = groupsByKey[key];
    if (!group) {
      group = { key: key, host: c.host, profiles: [], saved: true };
      groupsByKey[key] = group;
      groupOrder.push(group);
    }
    group.profiles.push(c);
    savedHosts[c.host] = true;
  });
  groupOrder.forEach(function(group) {
    var first = group.profiles[0] || {};
    var d = state.discovered[group.host];
    entries.push({
      key: group.key,
      host: group.host,
      name: consoleDisplayName(group.host, d, group.profiles),
      paired: group.profiles.some(function(c) { return !!c.registKeyB64; }),
      ps5: !!first.ps5,
      state: d ? d.state : 'unknown',
      app: d ? d.runningApp : '',
      saved: true,
      profiles: group.profiles.map(function(c) {
        return {
          id: entryId(c),
          host: c.host,
          ps5: !!c.ps5,
          paired: !!c.registKeyB64,
          label: profileDisplayName(c)
        };
      })
    });
  });
  Object.keys(state.discovered).forEach(function(host) {
    if (savedHosts[host]) return; // already shown as a saved entry
    var d = state.discovered[host];
    entries.push({
      key: host, host: host, name: d.hostName || host, paired: false,
      ps5: /ps5/i.test(d.hostType || ''), state: d.state, app: d.runningApp,
      saved: false, profiles: []
    });
  });

  var signature = JSON.stringify(entries.map(function(e) {
    return [
      e.key || '', e.host || '', e.name || '', e.paired ? 1 : 0,
      e.ps5 ? 1 : 0, e.state || '', e.app || '', e.saved ? 1 : 0,
      e.profiles.map(function(p) {
        return [p.id || '', p.label || '', p.paired ? 1 : 0].join(':');
      }).join(',')
    ];
  }));
  if (signature === state.consoleListSignature)
    return;
  state.consoleListSignature = signature;

  var focusedId = document.activeElement && document.activeElement.dataset
    ? document.activeElement.dataset.id : '';
  var focusedHost = document.activeElement && document.activeElement.dataset
    ? document.activeElement.dataset.host : '';
  var focusedDelete = document.activeElement &&
    document.activeElement.classList.contains('cc-del');
  var focusedProfile = document.activeElement &&
    document.activeElement.classList.contains('console-user-row');

  listEl.innerHTML = '';

  if (!entries.length) {
    listEl.innerHTML = '<p class="empty-hint searching">Searching for consoles on your network&hellip; ' +
      'None found yet — you can add one by IP below.</p>';
    return;
  }

  var STATE_LABEL = { ready: 'Ready', standby: 'Standby', unknown: 'Offline' };
  entries.forEach(function(e) {
    var multiProfile = e.profiles.length > 1;
    var firstProfile = e.profiles[0];
    var card = document.createElement('div');
    card.className = 'console-card';
    card.tabIndex = 0;
    card.dataset.host = e.host;
    card.dataset.ps5 = e.ps5 ? '1' : '0';
    card.dataset.paired = e.paired ? '1' : '0';
    card.dataset.multiProfile = multiProfile ? '1' : '0';
    if (!multiProfile && firstProfile) card.dataset.id = firstProfile.id;
    var stateLabel = STATE_LABEL[e.state] || e.state;
    var consoleType = e.ps5 ? 'PS5' : 'PS4';
    card.innerHTML =
      '<div class="cc-header">' +
        '<span class="cc-badge ' + (e.ps5 ? 'ps5' : 'ps4') +
          '" aria-label="' + consoleType + '" title="' + consoleType + '">' +
          consoleType + '</span>' +
        '<span class="cc-main">' +
          '<span class="name">' + escapeHtml(e.name) + '</span>' +
          '<span class="addr">' + escapeHtml(e.host) +
            (e.app ? ' &middot; ' + escapeHtml(e.app) : '') + '</span>' +
          (!multiProfile && firstProfile
            ? '<span class="cc-psn">' + escapeHtml(firstProfile.label) + '</span>'
            : '') +
        '</span>' +
        '<span class="cc-tags">' +
          (multiProfile
            ? '<span class="cc-paired">' + e.profiles.length + ' users</span>'
            : (e.paired
              ? '<span class="cc-paired">Paired</span>'
              : '<span class="cc-pair-hint">Pair</span>')) +
          '<span class="state ' + e.state + '">' + stateLabel + '</span>' +
          (e.saved && !multiProfile && firstProfile
            ? '<button class="cc-del" tabindex="0" data-id="' + escapeHtml(firstProfile.id) +
              '" data-del="' + escapeHtml(firstProfile.id) +
              '" aria-label="Remove this user">&#10005;</button>'
            : '') +
        '</span>' +
      '</div>' +
      (multiProfile
        ? '<div class="cc-users">' + e.profiles.map(function(p) {
          return '<div class="console-user-row" tabindex="0" data-nav data-id="' +
              escapeHtml(p.id) + '" data-host="' + escapeHtml(p.host) + '" data-ps5="' +
              (p.ps5 ? '1' : '0') + '" data-paired="' + (p.paired ? '1' : '0') + '">' +
              '<span class="cc-user-name">' + escapeHtml(p.label) + '</span>' +
              '<span class="cc-user-status">' + (p.paired ? 'Paired' : 'Pair') + '</span>' +
              '<button class="cc-del" tabindex="0" data-id="' + escapeHtml(p.id) +
                '" data-del="' + escapeHtml(p.id) +
                '" aria-label="Remove ' + escapeHtml(p.label) + '">&#10005;</button>' +
            '</div>';
        }).join('') + '</div>'
        : '');
    listEl.appendChild(card);
  });

  if (focusedId || focusedHost) {
    var selector = focusedId && focusedProfile
      ? '.console-user-row[data-id="' + cssEscape(focusedId) + '"]'
      : (focusedId
        ? '.console-card[data-id="' + cssEscape(focusedId) + '"], .console-user-row[data-id="' + cssEscape(focusedId) + '"]'
        : '.console-card[data-host="' + cssEscape(focusedHost) + '"]');
    var restored = listEl.querySelector(selector);
    if (restored) {
      if (focusedDelete) {
        var del = restored.classList.contains('cc-del') ? restored : restored.querySelector('.cc-del');
        if (del) restored = del;
      }
      restored.focus();
    }
  }
}

function escapeHtml(s) {
  var d = document.createElement('div');
  d.textContent = s == null ? '' : String(s);
  return d.innerHTML;
}

function cssEscape(s) {
  if (window.CSS && CSS.escape) return CSS.escape(s);
  return String(s).replace(/["\\]/g, '\\$&');
}

function activateConsole(card) {
  if (card.classList.contains('console-card') && card.dataset.multiProfile === '1') {
    var row = card.querySelector('.console-user-row');
    if (row) row.focus();
    return;
  }
  var host = card.dataset.host || (card.closest('.console-card') && card.closest('.console-card').dataset.host);
  var ps5 = card.dataset.ps5 === '1' ||
    (card.closest('.console-card') && card.closest('.console-card').dataset.ps5 === '1');
  if (card.dataset.paired !== '1') {
    // Prefilled-but-unpaired: carry its account/label into the pairing form so
    // only the 8-digit code is left to enter.
    var pre = card.dataset.id ? findConsoleById(card.dataset.id) : null;
    openRegist(host, ps5, pre && pre.accountB64, pre && pre.label);
    return;
  }
  // Paired. Resolve the specific saved entry (host + account) so we use the
  // right registration when a console is listed under more than one account.
  var entry = card.dataset.id ? findConsoleById(card.dataset.id) : null;
  if (!entry || !entry.registKeyB64) { openRegist(host, ps5); return; }
  connectSavedConsole(entry);
}

// Same /24 as the TV and a private address => the console is on this LAN.
function isPrivateIpv4(ip) {
  return /^10\./.test(ip) || /^192\.168\./.test(ip) ||
    /^172\.(1[6-9]|2\d|3[01])\./.test(ip);
}
function sameSubnetAsTv(host) {
  if (!state.tvIp || !host || !/^\d{1,3}(\.\d{1,3}){3}$/.test(host)) return false;
  return state.tvIp.split('.').slice(0, 3).join('.') ===
    host.split('.').slice(0, 3).join('.');
}

// How long to wait for discovery to answer before deciding a console is not on
// the LAN. Discovery replies normally arrive within ~1-2s of app start.
var DISCOVERY_GRACE_MS = 6000;

// Decide local vs. internet Remote Play. Previously *any* console that hadn't
// answered discovery yet (e.g. picked straight after launch, or when the
// router drops broadcast replies) was sent down the experimental PSN internet
// path, which surfaced as "PSN authentication" errors even though the console
// was sitting on the same network. Local is now preferred whenever the console
// is plausibly on the LAN; internet play is only used when it clearly isn't.
function connectSavedConsole(entry) {
  state.wakeRetry = null;
  if (state.pendingConnectTimer) {
    clearTimeout(state.pendingConnectTimer);
    state.pendingConnectTimer = null;
  }
  var discovered = !!state.discovered[entry.host];
  var lanAddress = isPrivateIpv4(entry.host) &&
    (sameSubnetAsTv(entry.host) || !state.tvIp);
  var token = REMOTE_PLAY_INTERNET_ENABLED
    && window.ChiakiPSN && window.ChiakiPSN.loadToken && window.ChiakiPSN.loadToken();

  if (discovered || lanAddress || !token) {
    if (window.__ctReport)
      window.__ctReport('route', 'local (discovered=' + discovered + ' lanAddress=' + lanAddress +
        ' state=' + (discovered ? state.discovered[entry.host].state : '?') + ')');
    var d0 = state.discovered[entry.host];
    if (d0 && d0.state === 'standby') { wakeThenStream(entry); return; }
    startStream(entry);
    return;
  }

  // Not discovered and not obviously local. If discovery only just started,
  // give it a moment before falling back to internet play.
  var waited = state.discoveryStartedAt ? (Date.now() - state.discoveryStartedAt) : 0;
  if (waited < DISCOVERY_GRACE_MS) {
    var remaining = DISCOVERY_GRACE_MS - waited;
    show('stream');
    setStreamOverlay('loading', 'Looking for your console\u2026',
      'Press Back to cancel', streamConsoleName(entry));
    var deadline = Date.now() + remaining;
    (function poll() {
      if (state.discovered[entry.host]) {
        state.pendingConnectTimer = null;
        startStream(entry);
        return;
      }
      if (Date.now() >= deadline) {
        state.pendingConnectTimer = null;
        if (window.__ctReport) window.__ctReport('route', 'remote (not found on LAN)');
        startRemoteStream(entry);
        return;
      }
      state.pendingConnectTimer = setTimeout(poll, 250);
    })();
    return;
  }
  if (window.__ctReport) window.__ctReport('route', 'remote (not found on LAN)');
  startRemoteStream(entry);
}

// Over-the-internet stream via the PSN signaling flow (psn-signaling.js).
function startRemoteStream(saved) {
  if (!saved || !saved.registKeyB64 || !saved.rpKeyB64) { openRegist(saved && saved.host, saved && saved.ps5); return; }
  var host = saved.host, ps5 = !!saved.ps5;
  setFailureStage('remote-session-start', '');
  resetStreamMilestones('remote ' + (ps5 ? 'ps5' : 'ps4'));
  show('stream');
  var video = document.getElementById('stream-video');
  video.muted = false; video.volume = 1.0;
  setStreamOverlay('loading', 'Connecting over the internet\u2026',
    'Press Back to cancel', streamConsoleName(saved));
  state.currentHost = host;
  state.currentIsPs5 = ps5;
  state.currentIsRemote = true;
  state.currentVideoProfile = streamVideoProfileFor(ps5, true);
  resetHud();
  state.streaming = true;
  startGamepadLoop();
  window.ChiakiPSN.connectRemote({
    host: host, ps5: ps5,
    registKeyB64: saved.registKeyB64, rpKeyB64: saved.rpKeyB64,
    id: saved.id || entryId(saved),
    accountB64: saved.accountB64 || '',
    duid: saved.duid || '',
    nickname: saved.nickname,
    label: saved.label,
    discoveredName: saved.discoveredName
  }).catch(function(e) {
    setFailureStage('remote-session-error', e && e.message ? e.message : 'failed');
    onStreamQuit({ reason: 'remote: ' + (e && e.message ? e.message : 'failed') });
  });
}

// Console is in rest mode: send the wake-up packet, wait for discovery to
// report it ready, then connect. Previously the app started a session against
// a sleeping console, which never answers.
var WAKE_TIMEOUT_MS = 45000;
function wakeThenStream(entry) {
  if (window.__ctReport) window.__ctReport('ui', 'waking console ' + entry.host);
  show('stream');
  setStreamOverlay('loading', 'Waking up your console\u2026', 'Press Back to cancel',
    streamConsoleName(entry));
  C.wakeup(entry.host, entry.registKeyB64, entry.ps5 ? 1 : 0);
  var started = Date.now(), lastWake = started;
  (function poll() {
    var d = state.discovered[entry.host];
    if (d && d.state === 'ready') {
      state.pendingConnectTimer = null;
      if (window.__ctReport) window.__ctReport('ui', 'console awake after ' + (Date.now() - started) + 'ms');
      // Give the console a moment to bring Remote Play up after waking.
      state.pendingConnectTimer = setTimeout(function() {
        state.pendingConnectTimer = null;
        state.wakeRetry = { entry: entry, left: 3 };
        startStream(entry);
      }, 3000);
      return;
    }
    if (Date.now() - started > WAKE_TIMEOUT_MS) {
      state.pendingConnectTimer = null;
      setStreamOverlay('error', 'Your console didn\u2019t wake up',
        'Check it\u2019s set to stay connected to the internet in rest mode \u00b7 press Back');
      return;
    }
    if (Date.now() - lastWake > 8000) {
      lastWake = Date.now();
      C.wakeup(entry.host, entry.registKeyB64, entry.ps5 ? 1 : 0);
    }
    state.pendingConnectTimer = setTimeout(poll, 500);
  })();
}

function wakeConsole(card) {
  var saved = card.dataset.id ? findConsoleById(card.dataset.id)
    : loadConsoles().find(function(c) { return c.host === card.dataset.host; });
  if (saved && saved.registKeyB64) {
    C.wakeup(saved.host, saved.registKeyB64, saved.ps5 ? 1 : 0);
  }
}

// ---------------------------------------------------------------------------
// Pairing
// ---------------------------------------------------------------------------
function autoRegistAvailable(host) {
  if (!host || !state.discovered[host] || !discoveredOnlineState(host)) return false;
  if (!window.ChiakiPSN || !window.ChiakiPSN.loadToken || !window.ChiakiPSN.autoRegister) return false;
  return !!window.ChiakiPSN.loadToken();
}

function updateAutoRegistButton() {
  var btn = document.getElementById('btn-regist-auto');
  if (!btn) return;
  var host = document.getElementById('regist-host').value.trim();
  btn.classList.toggle('hidden', !autoRegistAvailable(host));
}

function openRegist(host, ps5, account, label) {
  state.registTargetHost = host || '';
  document.getElementById('regist-host').value = host || '';
  document.getElementById('regist-target').value = ps5 ? 'ps5' : 'ps4';
  syncTvSelect('regist-target');
  document.getElementById('regist-account').value =
    (account != null && account !== '' && normalizeAccountId(account))
      ? normalizeAccountId(account) : defaultPairingAccount();
  document.getElementById('regist-label').value = label || '';
  document.getElementById('regist-status').textContent = '';
  updateAccountHint();
  updateAutoRegistButton();
  show('regist');
}

// Decimal account id string -> chiaki's 8-byte little-endian base64.
// No BigInt (older Tizen WebKit lacks it). Returns '' if out of range.
function accountDecimalToB64(decimal) {
  decimal = String(decimal || '').replace(/^0+/, '');
  if (!decimal || !/^\d{1,20}$/.test(decimal)) return '';
  var bytes = [];
  for (var i = 0; i < 8; i++) {
    var q = '', rem = 0;
    for (var j = 0; j < decimal.length; j++) {
      var n = rem * 10 + (decimal.charCodeAt(j) - 48);
      var d = Math.floor(n / 256);
      rem = n % 256;
      if (q || d) q += String(d);
    }
    bytes.push(rem);
    decimal = q || '0';
  }
  if (decimal !== '0') return ''; // didn't fit in 64 bits
  var bin = '';
  for (var k = 0; k < 8; k++) bin += String.fromCharCode(bytes[k]);
  return btoa(bin);
}

// Accept the PSN Account ID in any form people actually have it in and return
// the canonical base64 chiaki needs, or '' if it isn't a valid account id:
//  - the plain number (e.g. 1234567890123456789) — easiest on a TV remote
//  - base64, with or without '=' padding, URL-safe (-_) or standard (+/),
//    with stray spaces/newlines from copy-paste
// Previously only exact padded base64 was accepted; anything else failed
// pairing with "bad PSN account id".
function normalizeAccountId(input) {
  var raw = String(input || '').replace(/\s+/g, '');
  if (!raw) return '';
  if (/^\d+$/.test(raw)) {
    var fromDec = accountDecimalToB64(raw);
    if (fromDec) return fromDec;
    // fall through: an all-digit string could in theory be base64 too
  }
  var b = raw.replace(/-/g, '+').replace(/_/g, '/').replace(/=+$/, '');
  if (!/^[A-Za-z0-9+/]+$/.test(b)) return '';
  while (b.length % 4) b += '=';
  var bin;
  try { bin = atob(b); } catch (e) { return ''; }
  if (bin.length !== 8) return '';
  return btoa(bin);
}

// The account id from the PSN sign-in, if there is one.
function psnLoginAccountB64() {
  return normalizeAccountId(localStorage.getItem('psnRemoteAccountId') || '') ||
    normalizeAccountId(localStorage.getItem('psnRemoteAccountIdDecimal') || '');
}

// Value to pre-fill the pairing field with: the remembered one if valid,
// otherwise the account id from the PSN sign-in.
function defaultPairingAccount() {
  var saved = normalizeAccountId(localStorage.getItem(LOCAL_PAIRING_ACCOUNT_KEY) || '');
  return saved || psnLoginAccountB64();
}

// Live feedback on the entered PSN Account ID.
function updateAccountHint() {
  var hintEl = document.getElementById('regist-account-hint');
  if (!hintEl) return;
  var input = document.getElementById('regist-account').value.trim();
  if (!input) {
    hintEl.textContent = psnLoginAccountB64()
      ? 'Leave blank to use the account you signed in to PSN with.'
      : 'Enter your PSN Account ID (the number), or sign in to PSN in Settings to fill it automatically.';
    return;
  }
  var b64 = normalizeAccountId(input);
  hintEl.textContent = b64
    ? ('\u2713 Account ID ' + accountIdDecimal(b64))
    : 'Not a valid PSN Account ID \u2014 enter the number (up to 20 digits) or its base64 form.';
}

// Read + validate the pairing field, falling back to the PSN sign-in account.
function resolvePairingAccount(statusEl) {
  var input = document.getElementById('regist-account').value.trim();
  var b64 = input ? normalizeAccountId(input) : psnLoginAccountB64();
  if (!b64) {
    statusEl.textContent = input
      ? 'That PSN Account ID isn\u2019t valid. Enter the number (e.g. 1234567890123456789) or sign in to PSN in Settings.'
      : 'Enter your PSN Account ID, or sign in to PSN in Settings so it can be filled in automatically.';
    statusEl.className = 'status err';
    return '';
  }
  document.getElementById('regist-account').value = b64;
  return b64;
}

function submitRegist() {
  if (!state.moduleReady) {
    var waitStatus = document.getElementById('regist-status');
    waitStatus.textContent = moduleWaitMessage();
    waitStatus.className = state.moduleFailed ? 'status err' : 'status';
    return;
  }

  var host = document.getElementById('regist-host').value.trim();
  var ps5 = document.getElementById('regist-target').value === 'ps5';
  var label = document.getElementById('regist-label').value.trim();
  var pinText = document.getElementById('regist-pin').value.replace(/\s+/g, '');
  var pin = parseInt(pinText, 10);
  var status = document.getElementById('regist-status');

  if (!host || !/^\d{8}$/.test(pinText)) {
    status.textContent = 'Fill in the console IP and the 8-digit code shown on the console.';
    status.className = 'status err';
    return;
  }
  var account = resolvePairingAccount(status);
  if (!account) return;
  status.textContent = 'Pairing\u2026';
  status.className = 'status';
  localStorage.setItem(LOCAL_PAIRING_ACCOUNT_KEY, account);
  state.registTargetHost = host;
  state.registTargetPs5 = ps5;
  state.registTargetAccount = account;
  state.registTargetLabel = label;
  // TEMPORARY: ct_regist_start() now always dispatches asynchronously (it
  // has to run on the pthread worker main()/ct_init() use, not wherever this
  // click handler executes on \u2014 see CT_DISPATCH_TO_WORKER in bridge.cc), so
  // its return value here is just "queued", never a real pass/fail. Every
  // outcome, including immediate validation failures that used to show here
  // synchronously, now arrives via the "registFinished" event -> onRegistFinished().
  C.registStart(host, ps5 ? 1 : 0, account, pin >>> 0);
}

function submitAutoRegist() {
  if (!state.moduleReady) {
    var waitStatus = document.getElementById('regist-status');
    waitStatus.textContent = moduleWaitMessage();
    waitStatus.className = state.moduleFailed ? 'status err' : 'status';
    return;
  }

  var host = document.getElementById('regist-host').value.trim();
  var ps5 = document.getElementById('regist-target').value === 'ps5';
  var label = document.getElementById('regist-label').value.trim();
  var status = document.getElementById('regist-status');
  var d = state.discovered[host];

  if (!host || !d) {
    status.textContent = 'Automatic pairing needs the console to be found on your network first.';
    status.className = 'status err';
    return;
  }
  var account = resolvePairingAccount(status);
  if (!account) return;
  if (!window.ChiakiPSN || !window.ChiakiPSN.autoRegister || !window.ChiakiPSN.loadToken()) {
    status.textContent = 'Sign in to PSN first, then try automatic pairing again.';
    status.className = 'status err';
    return;
  }

  status.textContent = 'Pairing automatically via PSN...';
  status.className = 'status';
  localStorage.setItem(LOCAL_PAIRING_ACCOUNT_KEY, account);
  state.registTargetHost = host;
  state.registTargetPs5 = ps5;
  state.registTargetAccount = account;
  state.registTargetLabel = label;
  state.registTargetDuid = '';
  state.autoRegistActive = true;
  window.ChiakiPSN.autoRegister({
    host: host,
    ps5: ps5,
    accountB64: account,
    duid: '',
    nickname: d.hostName || '',
    label: label,
    discoveredName: d.hostName || ''
  }).catch(function(e) {
    onAutoRegistFinished({
      success: false,
      error: e && e.message ? e.message : 'automatic pairing failed'
    });
  });
}

function onRegistFinished(ev) {
  if (window.__ctReport) window.__ctReport('ui', 'onRegistFinished success=' + !!(ev && ev.success));
  var status = document.getElementById('regist-status');
  // This handler runs while chiaki's pairing thread is blocked waiting for it
  // to return. Free the pairing object on the next tick (after the thread
  // has been released) rather than from inside the callback.
  setTimeout(function() { if (C) C.registStop(); }, 0);
  if (ev.success) {
    upsertConsole({
      host: state.registTargetHost,
      ps5: !!state.registTargetPs5,
      nickname: ev.serverNickname,
      registKeyB64: ev.registKeyB64,
      rpKeyB64: ev.rpKeyB64,
      target: ev.target,
      accountB64: state.registTargetAccount || '',
      label: state.registTargetLabel || ''
    });
    status.textContent = 'Paired with ' + (ev.serverNickname || 'console') + '.';
    status.className = 'status ok';
    // Restart discovery only once pairing has fully wound down, so its
    // sockets aren't being torn down and recreated at the same moment.
    setTimeout(function() {
      if (window.__ctReport) window.__ctReport('ui', 'post-pair: show consoles');
      if (state.screen === 'regist') { show('consoles'); renderConsoleList(); }
      if (window.__ctReport) window.__ctReport('ui', 'post-pair: restart discovery');
      restartDiscovery(); // start polling the newly-paired console's status
      if (window.__ctReport) window.__ctReport('ui', 'post-pair: done');
    }, 1500);
  } else {
    status.textContent = ev.error ? ('Pairing failed: ' + ev.error)
      : 'Pairing failed. Check the code and that Remote Play is enabled.';
    status.className = 'status err';
  }
}

function onAutoRegistFinished(ev) {
  if (!state.autoRegistActive && !(ev && ev.success)) return;
  var status = document.getElementById('regist-status');
  state.autoRegistActive = false;
  setTimeout(function() { if (C) C.sessionStop(); }, 0);
  if (ev.success) {
    upsertConsole({
      host: state.registTargetHost,
      ps5: !!state.registTargetPs5,
      nickname: ev.serverNickname,
      registKeyB64: ev.registKeyB64,
      rpKeyB64: ev.rpKeyB64,
      target: ev.target,
      accountB64: state.registTargetAccount || '',
      label: state.registTargetLabel || '',
      duid: ev.duid || state.registTargetDuid || ''
    });
    status.textContent = 'Paired automatically with ' + (ev.serverNickname || 'console') + '.';
    status.className = 'status ok';
    setTimeout(function() {
      if (state.screen === 'regist') { show('consoles'); renderConsoleList(); }
      restartDiscovery();
    }, 1500);
  } else {
    status.textContent = 'Automatic pairing failed: ' +
      (ev.error || 'check PSN sign-in and Remote Play settings.');
    status.className = 'status err';
  }
}

// ---------------------------------------------------------------------------
// Settings
// ---------------------------------------------------------------------------
var resetDataArmedUntil = 0;
var settingsPage = 'video';
var NAT_STUN_HOST = 'stun.l.google.com';
var NAT_STUN_PORT = '19302';

function hasPsnRemoteLogin() {
  return !!(localStorage.getItem('psnOAuthToken') || localStorage.getItem('psnRefreshToken'));
}

function updateLocalNetworkChip() {
  var chip = document.getElementById('local-network-chip');
  if (!chip) return;
  chip.classList.toggle('hidden', Object.keys(state.discovered).length === 0);
}

function resetNatProbe() {
  state.natProbePending = false;
  if (state.natProbeTimer) {
    clearTimeout(state.natProbeTimer);
    state.natProbeTimer = null;
  }
  state.natStatus = 'idle';
  updateNatStatusChip();
}

function updateNatStatusChip() {
  var chip = document.getElementById('nat-status-chip');
  if (!chip) return;
  ['nat-checking', 'nat-good', 'nat-moderate', 'nat-blocked'].forEach(function(cls) {
    chip.classList.remove(cls);
  });

  var visible = hasPsnRemoteLogin() && state.natStatus !== 'idle';
  chip.classList.toggle('hidden', !visible);
  if (!visible) return;

  var labels = {
    checking: 'NAT: checking',
    good: 'NAT: Good',
    moderate: 'NAT: Moderate',
    blocked: 'NAT: Blocked'
  };
  chip.textContent = labels[state.natStatus] || 'NAT: unknown';
  chip.classList.add('nat-' + state.natStatus);
}

function classifyNatProbe(ev) {
  if (!ev || ev.error) return 'blocked';
  var candidates = Array.isArray(ev.candidates) ? ev.candidates : [];
  if (!candidates.length && ev.ip)
    candidates = [{ ip: ev.ip, port: ev.port, localPort: ev.localPort }];
  if (!candidates.length) return 'blocked';

  var allPreserved = candidates.every(function(c) {
    return c.localPort && c.port && Number(c.localPort) === Number(c.port);
  });
  return allPreserved ? 'good' : 'moderate';
}

function startNatProbe(force) {
  if (!hasPsnRemoteLogin() || !state.moduleReady || state.streaming ||
      !(window.ChiakiTizen && window.ChiakiTizen.psnTransport)) {
    updateNatStatusChip();
    return;
  }
  if (!force && state.natStatus !== 'idle') {
    updateNatStatusChip();
    return;
  }

  state.natStatus = 'checking';
  state.natProbePending = true;
  updateNatStatusChip();
  if (state.natProbeTimer) clearTimeout(state.natProbeTimer);
  state.natProbeTimer = setTimeout(function() {
    if (!state.natProbePending) return;
    state.natProbePending = false;
    state.natProbeTimer = null;
    state.natStatus = 'blocked';
    updateNatStatusChip();
  }, 9000);

  try {
    window.ChiakiTizen.psnTransport.stunGather(NAT_STUN_HOST, NAT_STUN_PORT);
  } catch (e) {
    state.natProbePending = false;
    clearTimeout(state.natProbeTimer);
    state.natProbeTimer = null;
    state.natStatus = 'blocked';
    updateNatStatusChip();
  }
}

function onNatProbeStun(ev) {
  if (!state.natProbePending) return;
  state.natProbePending = false;
  if (state.natProbeTimer) {
    clearTimeout(state.natProbeTimer);
    state.natProbeTimer = null;
  }
  state.natStatus = classifyNatProbe(ev);
  updateNatStatusChip();
}

function accountKeyForMatch(b64) {
  var dec = accountIdDecimal(b64);
  return dec || String(b64 || '').trim();
}

function currentPsnRemoteAccountB64() {
  return localStorage.getItem('psnRemoteAccountId') || '';
}

function currentPsnRemoteLabel() {
  var onlineId = localStorage.getItem('psnRemoteOnlineId') || '';
  if (onlineId) return onlineId;

  var accountB64 = currentPsnRemoteAccountB64();
  var accountDecimal = localStorage.getItem('psnRemoteAccountIdDecimal') || accountIdDecimal(accountB64);
  var accountKey = accountB64 ? accountKeyForMatch(accountB64) : accountDecimal;
  var saved = loadConsoles();

  for (var i = 0; i < saved.length; i++) {
    if (!saved[i].accountB64) continue;
    if (accountKeyForMatch(saved[i].accountB64) === accountKey)
      return profileDisplayName(saved[i]);
  }

  return accountDecimal ? ('ID ' + accountDecimal) : '';
}

function populatePsnProfileSelect() {
  var select = document.getElementById('setting-psn-profile');
  if (!select) return;
  var profiles = window.ChiakiPSN && window.ChiakiPSN.getProfiles
    ? window.ChiakiPSN.getProfiles() : [];
  var activeId = window.ChiakiPSN && window.ChiakiPSN.getActiveProfileId
    ? window.ChiakiPSN.getActiveProfileId() : '';
  select.innerHTML = '';
  if (!profiles.length) {
    var empty = document.createElement('option');
    empty.value = '';
    empty.text = 'No saved PSN logins';
    select.appendChild(empty);
  } else {
    profiles.forEach(function(profile) {
      var opt = document.createElement('option');
      opt.value = profile.id;
      opt.text = profile.label || profile.onlineId ||
        (profile.accountDecimal ? ('ID ' + profile.accountDecimal) : 'Saved PSN login');
      select.appendChild(opt);
    });
    select.value = activeId || profiles[0].id;
  }
  rebuildTvSelect('setting-psn-profile');
}

function activateSelectedPsnProfile() {
  var select = document.getElementById('setting-psn-profile');
  if (!select || !select.value || !window.ChiakiPSN || !window.ChiakiPSN.activateProfile)
    return;
  var profile = window.ChiakiPSN.activateProfile(select.value);
  if (profile && profile.accountB64)
    localStorage.setItem(LOCAL_PAIRING_ACCOUNT_KEY, profile.accountB64);
  schedulePersistentBackup();
  var tokenEl = document.getElementById('setting-psn-token');
  if (PSN_RAW_TOKEN_FIELD_ENABLED && tokenEl && window.ChiakiPSN.loadToken)
    tokenEl.value = window.ChiakiPSN.loadToken() || '';
  updatePsnStatusChip();
  startNatProbe(true);
  setSettingsStatus('Active PSN login: ' + currentPsnRemoteLabel(), 'ok');
}

function updatePsnStatusChip() {
  var chip = document.getElementById('psn-status-chip');
  if (!chip) return;
  var signedIn = hasPsnRemoteLogin();
  chip.classList.toggle('hidden', !signedIn);
  if (signedIn) {
    var label = currentPsnRemoteLabel();
    chip.textContent = label ? ('PSN: ' + label) : 'PSN signed in';
  }
}

function showSettingsPage(page, focusPanel) {
  settingsPage = page === 'psn' ? 'psn' : 'video';
  var videoPage = document.getElementById('settings-page-video');
  var psnPage = document.getElementById('settings-page-psn');
  var videoTab = document.getElementById('btn-settings-video-tab');
  var psnTab = document.getElementById('btn-settings-psn-tab');
  var panel = document.querySelector('#screen-settings .settings-panel');
  var screen = document.getElementById('screen-settings');
  if (videoPage) videoPage.classList.toggle('active', settingsPage === 'video');
  if (psnPage) psnPage.classList.toggle('active', settingsPage === 'psn');
  if (videoTab) videoTab.classList.toggle('active', settingsPage === 'video');
  if (psnTab) psnTab.classList.toggle('active', settingsPage === 'psn');
  if (panel) panel.classList.toggle('psn-page', settingsPage === 'psn');
  if (screen) screen.classList.toggle('psn-page-active', settingsPage === 'psn');
  document.getElementById('debug-report').classList.add('hidden');
  document.getElementById('settings-status').textContent = '';
  if (focusPanel) {
    var first = document.querySelector('#settings-page-' + settingsPage + ' [data-nav]');
    if (first) first.focus();
  }
}

function openSettings() {
  resetDataArmedUntil = 0;
  var settings = loadStreamSettings();
  document.getElementById('setting-resolution').value = String(settings.resolution);
  document.getElementById('setting-fps').value = String(settings.fps);
  document.getElementById('setting-hdr').value = settings.hdr ? '1' : '0';
  document.getElementById('setting-bitrate-local').value = String(settings.bitrateLocal);
  document.getElementById('setting-bitrate-remote').value = String(settings.bitrateRemote);
  document.getElementById('setting-codec').value = settings.codec;
  document.getElementById('setting-playback-mode').value = settings.playbackMode;
  syncAllTvSelects();
  var authRow = document.getElementById('setting-psn-auth-row');
  if (authRow) authRow.classList.toggle('hidden', !PSN_AUTH_ENABLED || !window.ChiakiPSN);
  var redirectEl = document.getElementById('setting-psn-redirect');
  if (redirectEl) redirectEl.value = '';
  var loginHelper = document.getElementById('psn-login-helper');
  if (loginHelper) loginHelper.classList.add('hidden');
  hidePsnLoginLink();
  var tokenRow = document.getElementById('setting-psn-token-row');
  if (tokenRow) tokenRow.classList.toggle('hidden', !PSN_RAW_TOKEN_FIELD_ENABLED);
  var tokenEl = document.getElementById('setting-psn-token');
  if (PSN_RAW_TOKEN_FIELD_ENABLED && tokenEl && window.ChiakiPSN)
    tokenEl.value = window.ChiakiPSN.loadToken() || '';
  populatePsnProfileSelect();
  document.getElementById('debug-report').classList.add('hidden');
  document.getElementById('settings-status').textContent = '';
  showSettingsPage('video', false);
  show('settings');
}

function setSettingsStatus(message, cls) {
  var status = document.getElementById('settings-status');
  status.textContent = message || '';
  status.className = 'status' + (cls ? ' ' + cls : '');
}

function openPsnLogin() {
  if (!window.ChiakiPSN || !window.ChiakiPSN.loginUrl) {
    setSettingsStatus('PSN login is not available in this build.', 'err');
    return;
  }
  var url = window.ChiakiPSN.loginUrl();
  var qr = document.getElementById('psn-login-qr');
  var urlEl = document.getElementById('psn-login-url');
  var helper = document.getElementById('psn-login-helper');
  if (qr)
    qr.src = 'https://api.qrserver.com/v1/create-qr-code/?size=390x390&margin=16&data='
      + encodeURIComponent(url);
  if (urlEl)
    urlEl.value = url;
  hidePsnLoginLink();
  if (helper)
    helper.classList.remove('hidden');
  setSettingsStatus('', '');
}

function hidePsnLoginLink() {
  var urlEl = document.getElementById('psn-login-url');
  var button = document.getElementById('btn-psn-show-link');
  if (urlEl) urlEl.classList.add('hidden');
  if (button) button.textContent = 'Show Link';
}

function togglePsnLoginLink() {
  var urlEl = document.getElementById('psn-login-url');
  var button = document.getElementById('btn-psn-show-link');
  if (!urlEl || !button) return;
  var show = urlEl.classList.contains('hidden');
  urlEl.classList.toggle('hidden', !show);
  button.textContent = show ? 'Hide Link' : 'Show Link';
  if (show) urlEl.focus();
}

function savePsnLogin() {
  var redirectEl = document.getElementById('setting-psn-redirect');
  var redirect = redirectEl ? redirectEl.value.trim() : '';
  if (!window.ChiakiPSN || !window.ChiakiPSN.exchangeRedirect) {
    setSettingsStatus('PSN login is not available in this build.', 'err');
    return;
  }
  setSettingsStatus('Saving PSN login...', '');
  window.ChiakiPSN.exchangeRedirect(redirect).then(function(result) {
    if (redirectEl) redirectEl.value = '';
    populatePsnProfileSelect();
    if (result && result.accountIdB64)
      localStorage.setItem(LOCAL_PAIRING_ACCOUNT_KEY, result.accountIdB64);
    schedulePersistentBackup();
    updatePsnStatusChip();
    startNatProbe(true);
    setSettingsStatus('PSN login saved: ' + currentPsnRemoteLabel(), 'ok');
  }).catch(function(err) {
    setSettingsStatus(err && err.message ? err.message : 'PSN login failed.', 'err');
  });
}

function clearPsnLogin() {
  if (window.ChiakiPSN && window.ChiakiPSN.clearTokens)
    window.ChiakiPSN.clearTokens();
  populatePsnProfileSelect();
  var helper = document.getElementById('psn-login-helper');
  if (helper) helper.classList.add('hidden');
  hidePsnLoginLink();
  var redirectEl = document.getElementById('setting-psn-redirect');
  if (redirectEl) redirectEl.value = '';
  var tokenEl = document.getElementById('setting-psn-token');
  if (tokenEl) tokenEl.value = '';
  updatePsnStatusChip();
  resetNatProbe();
  schedulePersistentBackup();
  setSettingsStatus(hasPsnRemoteLogin()
    ? ('Active PSN login: ' + currentPsnRemoteLabel())
    : 'PSN login cleared.', 'ok');
}

function saveSettings() {
  var settings = {
    resolution: parseInt(document.getElementById('setting-resolution').value, 10),
    fps: parseInt(document.getElementById('setting-fps').value, 10),
    bitrateLocal: parseInt(document.getElementById('setting-bitrate-local').value, 10) || 0,
    bitrateRemote: parseInt(document.getElementById('setting-bitrate-remote').value, 10) || 0,
    playbackMode: document.getElementById('setting-playback-mode').value,
    codec: document.getElementById('setting-codec').value
  };
  saveStreamSettings(settings);
  var tokenEl = document.getElementById('setting-psn-token');
  if (PSN_RAW_TOKEN_FIELD_ENABLED && tokenEl && window.ChiakiPSN) {
    var tok = tokenEl.value.trim();
    if (tok) window.ChiakiPSN.saveToken(tok);
  }
  var status = document.getElementById('settings-status');
  status.textContent = 'Saved.';
  status.className = 'status ok';
  setTimeout(function() { show('consoles'); renderConsoleList(); }, 500);
}

function redactDebugText(text) {
  return String(text == null ? '' : text)
    .replace(/\b(\d{1,3}\.\d{1,3}\.\d{1,3})\.\d{1,3}\b/g, '$1.x')
    .replace(/\b[A-Za-z0-9+/]{28,}={0,2}\b/g, '<redacted-token>');
}

function simpleObjectSummary(obj) {
  if (!obj) return 'unavailable';
  var out = {};
  var keys = [];
  try { keys = Object.keys(obj); } catch (e) {}
  [
    'model', 'manufacturer', 'buildVersion', 'name', 'version',
    'resolutionWidth', 'resolutionHeight', 'dotsPerInchWidth', 'dotsPerInchHeight',
    'physicalWidth', 'physicalHeight', 'networkType', 'ipAddress', 'ipv6Address',
    'macAddress', 'ssid', 'status', 'cable'
  ].forEach(function(k) {
    if (keys.indexOf(k) < 0) keys.push(k);
  });
  keys.forEach(function(k) {
    var v;
    try { v = obj[k]; } catch (e) { return; }
    if (v == null || typeof v === 'string' || typeof v === 'number' || typeof v === 'boolean')
      out[k] = v;
  });
  try { return redactDebugText(JSON.stringify(out)); }
  catch (e) { return 'unavailable'; }
}

function storageSummary() {
  var consoles = loadConsoles();
  var paired = 0, ps5 = 0, ps4 = 0;
  consoles.forEach(function(c) {
    if (c.registKeyB64 && c.rpKeyB64) paired++;
    if (c.ps5) ps5++; else ps4++;
  });
  var keys = [];
  try {
    for (var i = 0; i < localStorage.length; i++) keys.push(localStorage.key(i));
  } catch (e) {}
  keys.sort();
  var psnProfiles = 0;
  try {
    psnProfiles = window.ChiakiPSN && window.ChiakiPSN.getProfiles
      ? window.ChiakiPSN.getProfiles().length : 0;
  } catch (e) {}
  return [
    'savedConsoles=' + consoles.length,
    'paired=' + paired,
    'ps5=' + ps5,
    'ps4=' + ps4,
    'psnProfiles=' + psnProfiles,
    'localStorageKeys=' + keys.join(',')
  ].join(' ');
}

function compactJson(value) {
  try { return redactDebugText(JSON.stringify(value || {})); }
  catch (e) { return 'unavailable'; }
}

function appendSystemInfo(reportLines, render, done) {
  function complete() {
    if (done && !complete.done) {
      complete.done = true;
      done();
    }
  }

  if (!(window.tizen && tizen.systeminfo)) {
    reportLines.push('tizen.systeminfo: unavailable');
    render();
    complete();
    return;
  }

  var caps = [
    'http://tizen.org/system/model_name',
    'http://tizen.org/system/manufacturer',
    'http://tizen.org/system/platform.name',
    'http://tizen.org/system/platform.version',
    'http://tizen.org/system/build.string',
    'http://tizen.org/feature/platform.version',
    'http://tizen.org/feature/network.wifi',
    'http://tizen.org/feature/network.ethernet'
  ];
  caps.forEach(function(key) {
    try {
      var val = tizen.systeminfo.getCapability(key);
      if (val != null) reportLines.push('capability ' + key + '=' + redactDebugText(val));
    } catch (e) {}
  });
  render();

  var pending = 0;
  ['BUILD', 'DISPLAY', 'NETWORK', 'WIFI_NETWORK', 'ETHERNET_NETWORK'].forEach(function(prop) {
    try {
      pending++;
      tizen.systeminfo.getPropertyValue(prop, function(info) {
        reportLines.push('systeminfo ' + prop + '=' + simpleObjectSummary(info));
        render();
        if (--pending === 0) complete();
      }, function(err) {
        reportLines.push('systeminfo ' + prop + '=unavailable' +
          (err && err.name ? ' (' + err.name + ')' : ''));
        render();
        if (--pending === 0) complete();
      });
    } catch (e) {
      reportLines.push('systeminfo ' + prop + '=unavailable');
      render();
      pending--;
    }
  });
  if (pending > 0)
    setTimeout(complete, 1200);
  else
    complete();
}

function sendDebugReportText(report, status) {
  if (navigator.share) {
    navigator.share({ title: 'Chiaki for Tizen debug report', text: report }).then(function() {
      status.textContent = 'Debug report shared.';
      status.className = 'status ok';
    }, function() {
      status.textContent = 'Debug report shown below.';
      status.className = 'status ok';
    });
    return;
  }

  var body = encodeURIComponent(report.slice(0, 6000));
  var url = 'https://github.com/trent407/chiaki-tizen/issues/new?title=' +
    encodeURIComponent('TV debug report') + '&body=' + body;
  try {
    status.textContent = 'Opening issue page; report also shown below.';
    status.className = 'status ok';
    var w = window.open(url, '_blank');
    if (!w) location.href = url;
  } catch (e) {
    status.textContent = 'Debug report shown below.';
    status.className = 'status ok';
  }
}

function showDebugReport() {
  var reportEl = document.getElementById('debug-report');
  var status = document.getElementById('settings-status');
  var settings = loadStreamSettings();
  var backup = window.ChiakiTizenBackup && window.ChiakiTizenBackup.status
    ? window.ChiakiTizenBackup.status() : { status: 'unavailable' };
  var lines = [
    'Chiaki for Tizen debug report',
    'generated=' + new Date().toISOString(),
    'buildInfo=' + compactJson(window.__ctBuildInfo || {}),
    'location=' + redactDebugText(location.href),
    'userAgent=' + redactDebugText(navigator.userAgent || ''),
    'screen=' + screen.width + 'x' + screen.height +
      ' devicePixelRatio=' + (window.devicePixelRatio || 1),
    'moduleReady=' + state.moduleReady + ' moduleFailed=' + state.moduleFailed +
      ' screen=' + state.screen + ' streaming=' + state.streaming,
    'lastFailure stage=' + state.lastFailureStage +
      (state.lastFailureReason ? (' reason=' + redactDebugText(state.lastFailureReason)) : ''),
    'streamMilestones ' + milestoneSummary(),
    'streamSummary ' + compactJson(state.streamSummary),
    'streamIssuesTail ' + compactJson(state.streamIssues),
    'compatProbe ' + compactJson(state.compatProbe),
    'ui performanceMode=' + document.body.classList.contains('perf-ui') +
      ' tvModelYear=' + (state.tvModelYear || 'unknown'),
    'settings resolutionPreset=' + settings.resolution + ' fps=' + settings.fps +
      ' bitrateLocal=' + settings.bitrateLocal +
      ' bitrateRemote=' + settings.bitrateRemote +
      ' codec=' + settings.codec + ' playbackMode=' + settings.playbackMode,
    'storage ' + storageSummary(),
    'persistentBackup status=' + backup.status +
      ' restored=' + !!backup.restored +
      ' path=' + redactDebugText(backup.path || '') +
      (backup.error ? (' error=' + redactDebugText(backup.error)) : '')
  ];

  try {
    if (window.tizen && tizen.application) {
      var app = tizen.application.getCurrentApplication();
      if (app && app.appInfo)
        lines.push('appInfo=' + simpleObjectSummary(app.appInfo));
    }
  } catch (e) {}

  lines.push('diagnosticsTail:');
  if (window.__ctDiagnostics && window.__ctDiagnostics.length) {
    window.__ctDiagnostics.slice(-80).forEach(function(line) {
      lines.push(redactDebugText(line));
    });
  } else {
    lines.push('(none)');
  }

  function render() {
    reportEl.value = lines.join('\n');
  }

  reportEl.classList.remove('hidden');
  status.textContent = 'Collecting debug report...';
  status.className = 'status';
  render();
  appendSystemInfo(lines, render, function() {
    render();
    sendDebugReportText(reportEl.value, status);
  });
  reportEl.focus();
}

function resetSavedData() {
  var status = document.getElementById('settings-status');
  var now = Date.now();
  if (now > resetDataArmedUntil) {
    resetDataArmedUntil = now + 6000;
    status.textContent = 'Press Reset saved data again to clear consoles, pairing keys, token and settings.';
    status.className = 'status err';
    return;
  }

  try {
    localStorage.clear();
    // Prevent a bundled personal prefill.json from immediately rehydrating
    // data after an intentional privacy reset.
    localStorage.setItem('prefillApplied', '1');
  } catch (e) {}
  deletePersistentBackup();
  resetDataArmedUntil = 0;
  resetNatProbe();
  state.discovered = {};
  state.currentHost = null;
  state.lastStats = null;
  state.consoleListSignature = '';
  document.getElementById('setting-resolution').value = '3';
  document.getElementById('setting-fps').value = '30';
  document.getElementById('setting-hdr').value = '0';
  document.getElementById('setting-bitrate-local').value = '0';
  document.getElementById('setting-bitrate-remote').value = '0';
  document.getElementById('setting-codec').value = 'h265';
  document.getElementById('setting-playback-mode').value = 'tizen8';
  populatePsnProfileSelect();
  syncAllTvSelects();
  document.getElementById('setting-psn-token').value = '';
  document.getElementById('debug-report').classList.add('hidden');
  if (window.ChiakiPSN && window.ChiakiPSN.loadToken)
    window.ChiakiPSN.loadToken();
  renderConsoleList();
  restartDiscovery();
  status.textContent = 'Saved data cleared.';
  status.className = 'status ok';
}

// ---------------------------------------------------------------------------
// Streaming
// ---------------------------------------------------------------------------
function startStream(saved) {
  if (!state.moduleReady) return;

  if (!saved || !saved.registKeyB64 || !saved.rpKeyB64) {
    openRegist(saved && saved.host, saved && saved.ps5);
    return;
  }
  var host = saved.host, ps5 = !!saved.ps5;
  setFailureStage('local-session-start', '');
  state.streamConnected = false;
  resetStreamMilestones('local ' + (ps5 ? 'ps5' : 'ps4'));
  show('stream');
  var video = document.getElementById('stream-video');
  video.muted = false;
  video.volume = 1.0;
  setStreamOverlay('loading', 'Connecting\u2026', 'Press Back to cancel',
    streamConsoleName(saved));

  state.currentHost = host;
  state.currentIsPs5 = ps5;
  state.currentIsRemote = false;
  resetHud();
  var streamSettings = loadStreamSettings();
  // sessionStart dispatches asynchronously to the wasm worker (sockets can't
  // run on this thread — see CT_DISPATCH_TO_WORKER in bridge.cc), so its
  // return value is just "queued". Start failures arrive as a "quit" event
  // -> onStreamQuit, same path as any runtime disconnect.
  // HDR is PS5-only HEVC Main10; the bridge already ignores it for PS4, but
  // gate here too so a PS4 stream never even requests it.
  var videoProfile = streamVideoProfileFor(ps5, false);
  state.currentVideoProfile = videoProfile;
  var hdr = (ps5 && videoProfile.codec === CODEC_H265_HDR) ? 1 : 0;
  C.setPlaybackMode(streamSettings.playbackMode === 'tizen9' ? 1 : 0);
  try {
    C.sessionStart(host, ps5 ? 1 : 0, saved.registKeyB64, saved.rpKeyB64,
      streamSettings.resolution, streamSettings.fps, hdr,
      videoProfile.bitrate, videoProfile.codec);
  } catch (e) {
    // Older wasm without the hdr parameter: retry the 6-arg signature. HDR is
    // simply unavailable until the module is rebuilt from the current bridge.cc.
    C.sessionStartNoHdr(host, ps5 ? 1 : 0, saved.registKeyB64, saved.rpKeyB64,
      streamSettings.resolution, streamSettings.fps);
  }
  state.streaming = true;
  startGamepadLoop();
  armConnectWatchdog();
}

// If the stream hasn't connected within 30s, stop waiting and say so (Back
// works at any point too).
var CONNECT_TIMEOUT_MS = 30000;
function armConnectWatchdog() {
  if (state.connectWatchdog) clearTimeout(state.connectWatchdog);
  state.connectWatchdog = setTimeout(function() {
    state.connectWatchdog = null;
    if (!state.streaming || state.streamConnected) return;
    if (window.__ctReport) window.__ctReport('ui', 'connect watchdog fired');
    onStreamQuit({ reason: 'The console did not respond (timed out)' });
  }, CONNECT_TIMEOUT_MS);
}

function stopStream() {
  state.wakeRetry = null;
  if (state.pendingConnectTimer) {
    // Back pressed while still waiting for discovery: cancel and go back.
    clearTimeout(state.pendingConnectTimer);
    state.pendingConnectTimer = null;
    if (!state.streaming) { show('consoles'); renderConsoleList(); return; }
  }
  // Session already over (disconnected / failed to start): Back just leaves.
  if (!state.streaming) { leaveDeadStream(); return; }
  if (state.connectWatchdog) { clearTimeout(state.connectWatchdog); state.connectWatchdog = null; }
  var wasRemote = state.currentIsRemote;
  state.streaming = false;
  if (wasRemote && window.ChiakiTizen && window.ChiakiTizen.psnTransport)
    window.ChiakiTizen.psnTransport.wsClose();
  state.currentHost = null;
  state.currentIsPs5 = false;
  state.currentIsRemote = false;
  state.currentVideoProfile = null;
  stopGamepadLoop();
  closeHud();
  C.sessionStop();
  setStreamOverlay('leaving', 'Disconnecting\u2026', 'Returning to your consoles');
  setTimeout(leaveDeadStream, 1400);
}

function onStreamConnected() {
  state.streamConnected = true;
  state.wakeRetry = null;
  if (state.connectWatchdog) { clearTimeout(state.connectWatchdog); state.connectWatchdog = null; }
  markStreamMilestone('connectedAt');
  state.lastFailureStage = 'none';
  state.lastFailureReason = '';
  document.getElementById('stream-overlay').classList.add('hidden');
}

function onStreamQuit(ev) {
  if (window.__ctReport) window.__ctReport('ui', 'onStreamQuit streaming=' + state.streaming + ' reason=' + (ev && ev.reason));
  // A quit for a session we already stopped ourselves (Back/Return) — the
  // UI has moved on; don't flash "Disconnected" or yank focus away.
  if (state.connectWatchdog) { clearTimeout(state.connectWatchdog); state.connectWatchdog = null; }
  if (!state.streaming) return;
  // Just woke the console and it isn't ready for Remote Play yet (it reports
  // "ready" before Remote Play is up, and may still be at the profile
  // screen): retry a few times instead of giving up.
  var wr = state.wakeRetry;
  if (wr && !state.streamConnected && wr.left > 0) {
    wr.left--;
    if (window.__ctReport) window.__ctReport('ui', 'retrying after wake (' + wr.left + ' left), reason=' + (ev && ev.reason));
    state.streaming = false;
    if (C) C.sessionStop();
    stopGamepadLoop();
    setStreamOverlay('loading', 'Your console is starting up\u2026', 'Press Back to cancel',
      streamConsoleName(wr.entry));
    state.pendingConnectTimer = setTimeout(function() {
      state.pendingConnectTimer = null;
      startStream(wr.entry);
    }, 6000);
    return;
  }
  state.wakeRetry = null;
  markStreamMilestone('quitAt');
  setFailureStage('stream-quit', ev.reason || 'unknown');
  var wasRemote = state.currentIsRemote;
  state.streaming = false;
  // Free the native session now. Without this, a session that ended on its
  // own (console closed it, network drop, error) stayed allocated in the
  // wasm bridge and the next connect failed with "internal error (bad state)".
  if (C) C.sessionStop();
  if (wasRemote && window.ChiakiTizen && window.ChiakiTizen.psnTransport)
    window.ChiakiTizen.psnTransport.wsClose();
  state.currentHost = null;
  state.currentIsPs5 = false;
  state.currentIsRemote = false;
  state.currentVideoProfile = null;
  stopGamepadLoop();
  closeHud();
  if (isNormalQuit(ev)) {
    // Console went to rest mode / closed Remote Play: calm themed exit.
    setStreamOverlay('leaving', 'Disconnecting\u2026',
      friendlyQuitReason(ev.reason) + ' \u00b7 returning to your consoles');
    setTimeout(leaveDeadStream, 2200);
  } else {
    // Real error: keep it on screen longer with the recent log for a photo.
    setStreamOverlay('error', 'Disconnected: ' + friendlyQuitReason(ev.reason),
      'Press Back to return');
    showRecentLogOnOverlay();
    setTimeout(leaveDeadStream, 6000);
  }
}

// Console-side shutdowns that aren't failures (rest mode, Remote Play closed).
function isNormalQuit(ev) {
  var r = (ev && ev.reason) || '';
  return /Remote has disconnected|Server shut down|stopped/i.test(r);
}

// Show the last log lines under the overlay text (large enough to photograph),
// so if the app freezes here the lead-up is already on screen.
function showRecentLogOnOverlay() {
  var ov = document.getElementById('stream-overlay');
  if (!ov || !window.__ctRecentLines) return;
  var pre = document.getElementById('stream-overlay-log');
  if (!pre) {
    pre = document.createElement('pre');
    pre.id = 'stream-overlay-log';
    pre.style.cssText = 'margin:18px auto 0;max-width:92vw;text-align:left;font:18px/1.3 monospace;' +
      'color:#cfd8ea;white-space:pre-wrap;word-break:break-all;';
    ov.appendChild(pre);
  }
  pre.textContent = window.__ctRecentLines(14).join('\n');
}
function clearOverlayLog() {
  var pre = document.getElementById('stream-overlay-log');
  if (pre && pre.parentNode) pre.parentNode.removeChild(pre);
}

// Console went to rest mode / closed the stream: chiaki's wording is technical.
function friendlyQuitReason(reason) {
  if (!reason) return 'unknown';
  if (/Server shut down/i.test(reason)) return 'Console went to rest mode or closed Remote Play';
  if (/Remote has disconnected/i.test(reason)) return 'The console ended the session';
  return reason;
}

// Return to the console list from a stream screen whose session is over.
function leaveDeadStream() {
  clearOverlayLog();
  if (window.__ctReport) window.__ctReport('ui', 'leaveDeadStream streaming=' + state.streaming + ' screen=' + state.screen);
  if (state.streaming || state.screen !== 'stream') return;
  if (state.pendingConnectTimer) {
    clearTimeout(state.pendingConnectTimer);
    state.pendingConnectTimer = null;
  }
  show('consoles');
  renderConsoleList();
}

function onLoginPinRequest(ev) {
  var dlg = document.getElementById('login-pin-dialog');
  dlg.classList.remove('hidden');
  dlg.querySelector('h3').textContent = 'Console login PIN';
  var input = document.getElementById('login-pin');
  input.value = '';
  input.focus();
  if (ev.incorrect)
    dlg.querySelector('h3').textContent = 'PIN incorrect — try again';
}

// ---------------------------------------------------------------------------
// Stream HUD (yellow / "C" remote key): live stats + on-screen PS button
// ---------------------------------------------------------------------------
var RES_LABEL = { 3: '720p', 4: '1080p' };

function codecLabel(codec) {
  if (codec === CODEC_H265_HDR) return 'HDR10';
  if (codec === CODEC_H265) return 'H.265 HEVC';
  return 'H.264';
}

function bitrateText(kbps) {
  if (typeof kbps !== 'number' || !isFinite(kbps)) return '';
  return kbps >= 1000 ? (kbps / 1000).toFixed(1) + ' Mbps' : kbps + ' kbps';
}

function targetBitrateText() {
  var targetBitrate = state.currentVideoProfile && state.currentVideoProfile.bitrate;
  return targetBitrate ? ((targetBitrate / 1000) + ' Mbps target') : 'Auto';
}

function updateBitrateOverlay() {
  var value = document.getElementById('bitrate-overlay-value');
  var meta = document.getElementById('bitrate-overlay-meta');
  if (!value || !meta) return;
  var st = state.lastStats;
  if (st && typeof st.kbps === 'number') {
    value.textContent = bitrateText(st.kbps);
    meta.textContent = ((st.width && st.height) ? (st.width + '×' + st.height + ' · ') : '') +
      (st.fps ? (st.fps + ' fps') : 'streaming');
  } else {
    value.textContent = targetBitrateText();
    meta.textContent = 'waiting for stream stats';
  }
}

function toggleBitrateOverlay() {
  state.bitrateOverlayOpen = !state.bitrateOverlayOpen;
  var el = document.getElementById('bitrate-overlay');
  if (!el) return;
  updateBitrateOverlay();
  el.classList.toggle('hidden', !state.bitrateOverlayOpen);
}

function closeBitrateOverlay() {
  state.bitrateOverlayOpen = false;
  var el = document.getElementById('bitrate-overlay');
  if (el) el.classList.add('hidden');
}

function openHud() {
  state.hudOpen = true;
  document.getElementById('stream-hud').classList.remove('hidden');
  state.hudFocusIndex = 0;
  populateHud();
  hudApplyFocus();
}
function closeHud() {
  state.hudOpen = false;
  document.getElementById('stream-hud').classList.add('hidden');
}
function resetHud() {
  state.lastStats = null;
  closeHud();
  closeBitrateOverlay();
}
function hudNavEls() {
  return Array.prototype.slice.call(
    document.querySelectorAll('#stream-hud [data-hud-nav]'));
}
function hudApplyFocus() {
  var els = hudNavEls();
  els.forEach(function(el, i) {
    el.classList.toggle('hud-nav-focus', i === (state.hudFocusIndex || 0));
  });
}
function hudMoveFocus(delta) {
  var els = hudNavEls();
  if (!els.length) return;
  state.hudFocusIndex = Math.min(els.length - 1,
    Math.max(0, (state.hudFocusIndex || 0) + delta));
  hudApplyFocus();
}
function hudActivate() {
  var el = hudNavEls()[state.hudFocusIndex || 0];
  if (!el) return;
  if (el.id === 'hud-home') pulsePs();
  else if (el.id === 'hud-close') closeHud();
}
// Send a brief PS-button press to the console (works around the physical
// PS/Guide button being swallowed by the TV when the pad is paired to the TV).
function pulsePs() {
  state.remoteButtons |= BTN.PS;
  setTimeout(function() { state.remoteButtons &= ~BTN.PS; }, 200);
}
function populateHud() {
  var s = loadStreamSettings();
  var st = state.lastStats;
  document.getElementById('hud-res').textContent =
    (st && st.width) ? (st.width + '×' + st.height)
                     : (RES_LABEL[s.resolution] || ('preset ' + s.resolution));
  document.getElementById('hud-fps').textContent =
    ((st && st.fps) ? st.fps : s.fps) + ' fps';
  var brEl = document.getElementById('hud-bitrate');
  if (st && typeof st.kbps === 'number')
    brEl.textContent = bitrateText(st.kbps);
  else
    brEl.textContent = targetBitrateText();
  var requestedCodec = state.currentVideoProfile ? state.currentVideoProfile.codec
    : codecValue(s.codec, true);
  document.getElementById('hud-codec').textContent = codecLabel(requestedCodec);
  var hdrEl = document.getElementById('hud-hdr');
  if (st) {
    hdrEl.textContent = st.hdr ? 'Active (HEVC HDR10)' : 'Off';
    hdrEl.className = st.hdr ? 'ok' : 'off';
  } else {
    var requestedHdr = requestedCodec === CODEC_H265_HDR;
    hdrEl.textContent = requestedHdr ? 'Requested' : 'Off';
    hdrEl.className = requestedHdr ? '' : 'off';
  }
  document.getElementById('hud-ip').textContent = state.currentHost || '—';
}

// ---------------------------------------------------------------------------
// Controller input: HTML5 Gamepad API (DualShock/DualSense over Bluetooth)
// with the TV remote as a minimal fallback.
// ---------------------------------------------------------------------------
function startGamepadLoop() {
  startUiGamepadNav();
  var AXIS = 32767;
  function poll() {
    if (!state.streaming) return;
    var pads = navigator.getGamepads ? navigator.getGamepads() : [];
    var gp = null;
    for (var i = 0; i < pads.length; i++) if (pads[i]) { gp = pads[i]; break; }

    var buttons = state.remoteButtons;
    var l2 = 0, r2 = 0, lx = 0, ly = 0, rx = 0, ry = 0;

    if (gp) {
      var b = gp.buttons;
      var pressed = function(i) { return b[i] && b[i].pressed; };
      // Standard mapping: 0=A(cross) 1=B(circle) 2=X(square) 3=Y(triangle)
      if (pressed(0)) buttons |= BTN.CROSS;
      if (pressed(1)) buttons |= BTN.MOON;
      if (pressed(2)) buttons |= BTN.BOX;
      if (pressed(3)) buttons |= BTN.PYRAMID;
      if (pressed(4)) buttons |= BTN.L1;
      if (pressed(5)) buttons |= BTN.R1;
      if (pressed(8)) buttons |= BTN.SHARE;
      if (pressed(9)) buttons |= BTN.OPTIONS;
      if (pressed(10)) buttons |= BTN.L3;
      if (pressed(11)) buttons |= BTN.R3;
      if (pressed(12)) buttons |= BTN.DPAD_UP;
      if (pressed(13)) buttons |= BTN.DPAD_DOWN;
      if (pressed(14)) buttons |= BTN.DPAD_LEFT;
      if (pressed(15)) buttons |= BTN.DPAD_RIGHT;
      if (pressed(16)) buttons |= BTN.PS;
      if (pressed(17)) buttons |= BTN.TOUCHPAD;
      l2 = b[6] ? Math.round(b[6].value * 255) : 0;
      r2 = b[7] ? Math.round(b[7].value * 255) : 0;
      lx = Math.round((gp.axes[0] || 0) * AXIS);
      ly = Math.round((gp.axes[1] || 0) * AXIS);
      rx = Math.round((gp.axes[2] || 0) * AXIS);
      ry = Math.round((gp.axes[3] || 0) * AXIS);
    }

    C.controllerState(buttons >>> 0, l2, r2, lx, ly, rx, ry);
    state.gamepadTimer = requestAnimationFrame(poll);
  }
  state.gamepadTimer = requestAnimationFrame(poll);
}

function stopGamepadLoop() {
  if (state.gamepadTimer) cancelAnimationFrame(state.gamepadTimer);
  state.gamepadTimer = null;
  state.remoteButtons = 0;
  stopRumble();
}

// ---------------------------------------------------------------------------
// Controller navigation for the app's own screens.
// Before the first stream the TV turns a paired controller's buttons into
// arrow/Enter key presses. Once the stream has used the Gamepad API, the TV
// stops doing that, so after disconnecting the controller couldn't drive the
// menus. From then on, poll the controller here and feed the same key
// handler: D-pad / left stick = arrows, Cross = OK, Circle = Back.
// (Not started before the first stream, to avoid double inputs while the
// TV's own key emulation is still active.)
// ---------------------------------------------------------------------------
var uiPad = { running: false, held: {}, nextRepeat: {} };
function startUiGamepadNav() {
  if (uiPad.running || !navigator.getGamepads) return;
  uiPad.running = true;
  var MAP = [
    { key: KEY.UP,    test: function(gp) { return btn(gp, 12) || (gp.axes[1] || 0) < -0.6; } },
    { key: KEY.DOWN,  test: function(gp) { return btn(gp, 13) || (gp.axes[1] || 0) > 0.6; } },
    { key: KEY.LEFT,  test: function(gp) { return btn(gp, 14) || (gp.axes[0] || 0) < -0.6; } },
    { key: KEY.RIGHT, test: function(gp) { return btn(gp, 15) || (gp.axes[0] || 0) > 0.6; } },
    { key: KEY.ENTER,  test: function(gp) { return btn(gp, 0); }, noRepeat: true }, // Cross
    { key: KEY.BACK,   test: function(gp) { return btn(gp, 1); }, noRepeat: true }, // Circle
    { key: KEY.YELLOW, test: function(gp) { return btn(gp, 2); }, noRepeat: true }, // Square = pair
    { key: KEY.GREEN,  test: function(gp) { return btn(gp, 3); }, noRepeat: true }  // Triangle = wake
  ];
  function btn(gp, i) { return !!(gp.buttons[i] && gp.buttons[i].pressed); }
  function press(code) {
    var panel = document.getElementById('ct-crash-panel');
    if (panel) {
      if (code === KEY.ENTER || code === KEY.BACK) panel.parentNode.removeChild(panel);
      return;
    }
    var ev = { keyCode: code, defaultPrevented: false, target: document.activeElement, synthetic: true,
      preventDefault: function() { this.defaultPrevented = true; }, stopPropagation: function() {} };
    try { handleAppKey(ev); } catch (e) {}
    // A real Enter key also triggers the browser's default action (clicking
    // the focused button/link/checkbox, opening the keyboard for a text
    // field) when the app doesn't handle it itself. Do the same for Cross.
    if (code === KEY.ENTER && !ev.defaultPrevented) {
      var el = document.activeElement;
      if (el && el !== document.body) {
        var tag = el.tagName;
        if (tag === 'INPUT' && /^(text|search|password|number|email|tel|url|)$/i.test(el.type || '')) {
          el.focus();
          try { el.click(); } catch (e2) {}
        } else if (tag === 'SELECT') {
          el.focus();
        } else if (typeof el.click === 'function') {
          el.click();
        }
      }
    }
  }
  function poll() {
    requestAnimationFrame(poll);
    if (state.streaming) { uiPad.wasStreaming = true; return; } // the stream owns the pad
    var pads = navigator.getGamepads();
    var gp = null;
    for (var i = 0; i < pads.length; i++) if (pads[i]) { gp = pads[i]; break; }
    if (!gp) { uiPad.held = {}; return; }
    var now = Date.now();
    if (uiPad.wasStreaming) {
      // Just left a stream: buttons still held from the game must not
      // trigger menu actions; they count once released and pressed again.
      uiPad.wasStreaming = false;
      for (var h = 0; h < MAP.length; h++) uiPad.held[MAP[h].key] = MAP[h].test(gp);
      return;
    }
    for (var m = 0; m < MAP.length; m++) {
      var entry = MAP[m];
      var down = entry.test(gp);
      if (down && !uiPad.held[entry.key]) {
        uiPad.held[entry.key] = true;
        uiPad.nextRepeat[entry.key] = now + 450;
        press(entry.key);
      } else if (down && !entry.noRepeat && now >= uiPad.nextRepeat[entry.key]) {
        uiPad.nextRepeat[entry.key] = now + 140;
        press(entry.key);
      } else if (!down) {
        uiPad.held[entry.key] = false;
      }
    }
  }
  requestAnimationFrame(poll);
}

// ---------------------------------------------------------------------------
// Rumble: drive the Gamepad API vibration actuator from chiaki rumble events.
// This is the one DualSense output reachable on a TV-paired pad (haptics/
// adaptive triggers need raw HID, which Tizen's web sandbox doesn't expose).
// chiaki emits { left, right } 0-255: left = low-frequency (strong) motor,
// right = high-frequency (weak). The Web effect has a finite duration, so a
// held rumble is kept alive by re-issuing it until a zero update arrives.
// ---------------------------------------------------------------------------
var rumbleState = { strong: 0, weak: 0, timer: null };

function applyRumble() {
  var pads = navigator.getGamepads ? navigator.getGamepads() : [];
  for (var i = 0; i < pads.length; i++) {
    var gp = pads[i];
    if (!gp || !gp.vibrationActuator || !gp.vibrationActuator.playEffect) continue;
    try {
      gp.vibrationActuator.playEffect('dual-rumble', {
        duration: 1000, startDelay: 0,
        strongMagnitude: rumbleState.strong, weakMagnitude: rumbleState.weak
      });
    } catch (e) { /* actuator not available on this pad/platform */ }
  }
}

function onRumble(left, right) {
  rumbleState.strong = Math.max(0, Math.min(1, (left || 0) / 255));
  rumbleState.weak = Math.max(0, Math.min(1, (right || 0) / 255));
  if (rumbleState.timer) { clearInterval(rumbleState.timer); rumbleState.timer = null; }
  applyRumble();
  if (rumbleState.strong > 0 || rumbleState.weak > 0)
    rumbleState.timer = setInterval(applyRumble, 900); // outlast the 1s effect
}

function stopRumble() {
  rumbleState.strong = 0; rumbleState.weak = 0;
  if (rumbleState.timer) { clearInterval(rumbleState.timer); rumbleState.timer = null; }
  var pads = navigator.getGamepads ? navigator.getGamepads() : [];
  for (var i = 0; i < pads.length; i++) {
    var gp = pads[i];
    if (!gp || !gp.vibrationActuator) continue;
    try {
      if (gp.vibrationActuator.reset) gp.vibrationActuator.reset();
      else if (gp.vibrationActuator.playEffect)
        gp.vibrationActuator.playEffect('dual-rumble',
          { duration: 0, strongMagnitude: 0, weakMagnitude: 0 });
    } catch (e) {}
  }
}

// TV remote → controller while streaming
var REMOTE_MAP = {};
REMOTE_MAP[KEY.UP] = BTN.DPAD_UP;
REMOTE_MAP[KEY.DOWN] = BTN.DPAD_DOWN;
REMOTE_MAP[KEY.LEFT] = BTN.DPAD_LEFT;
REMOTE_MAP[KEY.RIGHT] = BTN.DPAD_RIGHT;
REMOTE_MAP[KEY.ENTER] = BTN.CROSS;
REMOTE_MAP[KEY.PLAYPAUSE] = BTN.OPTIONS;
REMOTE_MAP[KEY.PLAY] = BTN.OPTIONS;

// ---------------------------------------------------------------------------
// Global key handling
// ---------------------------------------------------------------------------
document.addEventListener('keydown', handleAppKey);
function handleAppKey(e) {
  var code = e.keyCode;
  if (window.__ctRemoteLog && window.__ctReport)
    window.__ctReport('key', code + ' screen=' + state.screen + ' streaming=' + state.streaming);

  if (state.screen === 'stream') {
    var pinDlg = document.getElementById('login-pin-dialog');
    if (!pinDlg.classList.contains('hidden')) return; // let the input take it

    // HUD open: the remote drives the overlay, not the game.
    if (state.hudOpen) {
      e.preventDefault();
      switch (code) {
        case KEY.LEFT: case KEY.UP: hudMoveFocus(-1); break;
        case KEY.RIGHT: case KEY.DOWN: hudMoveFocus(1); break;
        case KEY.ENTER: hudActivate(); break;
        case KEY.YELLOW: case KEY.BACK: case KEY.EXIT: closeHud(); break;
      }
      return;
    }

    // Keep Samsung color keys app-reserved while streaming too. They should not
    // silently become PlayStation face buttons.
    if (code === KEY.BLUE) {
      e.preventDefault();
      window.__ctToggleDebugLog && window.__ctToggleDebugLog();
      return;
    }
    if (code === KEY.YELLOW) {
      e.preventDefault();
      openHud();
      return;
    }
    if (code === KEY.GREEN) {
      e.preventDefault();
      toggleBitrateOverlay();
      return;
    }
    if (code === KEY.RED) {
      e.preventDefault();
      return;
    }
    if (code === KEY.BACK || code === KEY.EXIT || code === KEY.STOP) {
      e.preventDefault();
      stopStream();
      return;
    }
    if (REMOTE_MAP[code] !== undefined) {
      e.preventDefault();
      state.remoteButtons |= REMOTE_MAP[code];
      return;
    }
    return;
  }

  if (openTvSelectId && (code === KEY.BACK || code === KEY.EXIT)) {
    e.preventDefault();
    closeTvSelect(true);
    return;
  }

  if (handleSettingsDirectionalFocus(code)) {
    e.preventDefault();
    return;
  }

  switch (code) {
    case KEY.UP: e.preventDefault(); focusCardIfOnDelete(); moveFocus(-1); break;
    case KEY.DOWN: e.preventDefault(); focusCardIfOnDelete(); moveFocus(1); break;
    case KEY.LEFT: {
      var dl = document.activeElement;
      if (dl && dl.classList.contains('cc-del')) {
        e.preventDefault();
        var rowLeft = dl.closest('.console-user-row');
        if (rowLeft) rowLeft.focus();
        else dl.closest('.console-card').focus();
      }
      else if (dl && dl.classList.contains('console-user-row')) {
        e.preventDefault();
        dl.closest('.console-card').focus();
      }
      else moveFocus(-1);
      break;
    }
    case KEY.RIGHT: {
      var dr = document.activeElement;
      var rowRight = dr && dr.classList.contains('console-card') && dr.dataset.multiProfile === '1'
        ? dr.querySelector('.console-user-row') : null;
      var del = dr && (dr.classList.contains('console-card') || dr.classList.contains('console-user-row'))
        ? dr.querySelector('.cc-del') : null;
      if (rowRight) { e.preventDefault(); rowRight.focus(); }
      else if (del) { e.preventDefault(); del.focus(); }
      else moveFocus(1);
      break;
    }
    case KEY.ENTER: {
      var el = document.activeElement;
      if (el && (el.classList.contains('console-card') || el.classList.contains('console-user-row'))) {
        e.preventDefault();
        activateConsole(el);
      }
      else if (el && el.classList.contains('cc-del')) { e.preventDefault(); removeConsoleById(el.dataset.del); }
      break;
    }
    case KEY.GREEN: { // Triangle hint = wake
      var el2 = focusedConsoleTarget() || focusedConsoleCard();
      if (el2) wakeConsole(el2);
      break;
    }
    case KEY.YELLOW: { // Square hint = pair
      var el3 = focusedConsoleTarget() || focusedConsoleCard();
      if (el3) openRegist(el3.dataset.host, el3.dataset.ps5 === '1');
      break;
    }
    case KEY.BLUE: // TEMPORARY: toggle the debug log panel (see index.html)
      window.__ctToggleDebugLog && window.__ctToggleDebugLog();
      break;
    case KEY.CHANNEL_UP: // TEMPORARY: scroll #ct-debug-log
    case KEY.CHANNEL_DOWN: {
      var logEl = document.getElementById('ct-debug-log');
      if (logEl) {
        e.preventDefault();
        logEl.scrollTop += (code === KEY.CHANNEL_UP ? -1 : 1) * (logEl.clientHeight * 0.8);
      }
      break;
    }
    case KEY.BACK:
      e.preventDefault();
      if (state.screen === 'regist' || state.screen === 'settings') show('consoles');
      else if (window.tizen && tizen.application)
      {
        if (window.__ctMarkCleanExit) window.__ctMarkCleanExit();
        tizen.application.getCurrentApplication().exit();
      }
      break;
  }
}

document.addEventListener('keyup', function(e) {
  if (state.screen === 'stream' && REMOTE_MAP[e.keyCode] !== undefined)
    state.remoteButtons &= ~REMOTE_MAP[e.keyCode];
});

// ---------------------------------------------------------------------------
// Wire up buttons + register TV keys
// ---------------------------------------------------------------------------
document.getElementById('btn-add-manual').addEventListener('click', function() {
  openRegist('', true); // blank IP; default to PS5
});
document.getElementById('btn-settings').addEventListener('click', function() {
  openSettings();
});
document.getElementById('btn-settings-video-tab').addEventListener('click', function() {
  showSettingsPage('video', true);
});
document.getElementById('btn-settings-psn-tab').addEventListener('click', function() {
  showSettingsPage('psn', true);
});
document.getElementById('btn-regist-go').addEventListener('click', submitRegist);
document.getElementById('btn-regist-auto').addEventListener('click', submitAutoRegist);
document.getElementById('btn-regist-cancel').addEventListener('click', function() {
  C && C.registStop();
  state.autoRegistActive = false;
  show('consoles');
});
document.getElementById('btn-settings-save').addEventListener('click', saveSettings);
document.getElementById('btn-debug-report').addEventListener('click', showDebugReport);
document.getElementById('btn-debug-log-target').addEventListener('click', function() {
  var ip = document.getElementById('setting-debug-log-target').value.trim();
  localStorage.setItem(DEBUG_LOG_KEY, ip);
  startNetworkDebugLog(ip);
});
document.getElementById('btn-reset-data').addEventListener('click', resetSavedData);
document.getElementById('btn-settings-cancel').addEventListener('click', function() {
  show('consoles');
});
document.getElementById('btn-psn-debug-report').addEventListener('click', showDebugReport);
document.getElementById('btn-psn-reset-data').addEventListener('click', resetSavedData);
document.getElementById('btn-psn-cancel-settings').addEventListener('click', function() {
  show('consoles');
});
document.getElementById('btn-psn-login').addEventListener('click', openPsnLogin);
document.getElementById('setting-psn-profile').addEventListener('change', activateSelectedPsnProfile);
document.getElementById('btn-psn-show-link').addEventListener('click', togglePsnLoginLink);
document.getElementById('btn-psn-save').addEventListener('click', savePsnLogin);
document.getElementById('btn-psn-clear').addEventListener('click', clearPsnLogin);
document.getElementById('btn-login-pin').addEventListener('click', function() {
  var pin = document.getElementById('login-pin').value.trim();
  if (pin) {
    C.setLoginPin(pin);
    document.getElementById('login-pin-dialog').classList.add('hidden');
  }
});
document.getElementById('console-list').addEventListener('click', function(e) {
  var del = e.target.closest('.cc-del');
  if (del) { e.stopPropagation(); removeConsoleById(del.dataset.del); return; }
  var row = e.target.closest('.console-user-row');
  if (row) { e.stopPropagation(); activateConsole(row); return; }
  var card = e.target.closest('.console-card');
  if (card) activateConsole(card);
});
document.getElementById('regist-account').addEventListener('input', updateAccountHint);
document.getElementById('regist-host').addEventListener('input', updateAutoRegistButton);
document.getElementById('hud-home').addEventListener('click', pulsePs);
document.getElementById('hud-close').addEventListener('click', closeHud);

// Register the non-default remote keys we rely on
if (window.tizen && tizen.tvinputdevice) {
  ['ColorF0Red', 'ColorF1Green', 'ColorF2Yellow', 'ColorF3Blue',
   'MediaPlayPause', 'MediaPlay', 'MediaPause', 'MediaStop', 'Exit',
   'ChannelUp', 'ChannelDown' // TEMPORARY: scroll #ct-debug-log
  ].forEach(function(k) {
    try { tizen.tvinputdevice.registerKey(k); } catch (err) { /* optional */ }
  });
}

function bootApp() {
  initTvSelects();
  updateLocalNetworkChip();
  updatePsnStatusChip();
  updateNatStatusChip();

  // Restore remembered local-pairing Account ID. PSN Remote login uses separate
  // storage so it cannot overwrite this field.
  document.getElementById('regist-account').value = defaultPairingAccount();

  setModuleStatus(state.moduleStatus, false);
  setTimeout(function() {
    if (!state.moduleReady) {
      // TEMPORARY: used to dump the full pipe-joined diagnosticTrail() here,
      // which duplicated (and visually fought with) the persistent
      // #ct-debug-log panel in index.html now that it shows the same history
      // continuously. Keep this short — the full trail is already on screen.
      // Was gated at 12s, which turned out to be a false-alarm deadline: spawning
      // PTHREAD_POOL_SIZE=16 workers (each importing a ~740KB script) plus real
      // init can legitimately take longer than that on TV-class hardware, so this
      // fired and left stale "still loading" text sitting around even on runs
      // that went on to boot successfully a few seconds later. Bumped to 30s.
      var message = state.moduleFailed ? state.moduleStatus :
        'Still loading Chiaki core after 30s — see debug log below.';
      setModuleStatus(message, false);
      document.getElementById('console-list').innerHTML =
        '<p class="empty-hint">' + escapeHtml(message) + '</p>';
      hideSplash();
    }
  }, 30000);

  applyPrefill();
  show('consoles');
  renderConsoleList();

  if (window.Module && Module.runtimeReady)
    window.ChiakiTizen._onModuleReady();
}

restorePersistentBackup(bootApp);

})();
