#!/usr/bin/env python3
"""
Chiaki for Tizen - debug log receiver.

Run this on a computer on the same network as the TV, then in the TV app go to
Settings, type this computer's IP into "Debug log to computer" and press
"Start debug log". Every log line from the TV appears here and is saved to a
file next to this script. Keeps receiving even if the TV app freezes.

    python3 debug_log_receiver.py          (macOS / Linux)
    py debug_log_receiver.py               (Windows)

Press Ctrl+C to stop. No extra packages needed.
"""
import datetime
import os
import socket
import sys

PORT = 9999


def local_ips():
    ips = set()
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("8.8.8.8", 80))  # no packets sent; just picks the LAN interface
        ips.add(s.getsockname()[0])
        s.close()
    except OSError:
        pass
    try:
        for info in socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET):
            ip = info[4][0]
            if not ip.startswith("127."):
                ips.add(ip)
    except OSError:
        pass
    return sorted(ips)


def main():
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    try:
        sock.bind(("0.0.0.0", PORT))
    except OSError as e:
        print(f"Could not listen on UDP port {PORT}: {e}")
        print("Is another copy of this script already running?")
        sys.exit(1)

    stamp = datetime.datetime.now().strftime("%Y%m%d-%H%M%S")
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                        f"chiaki-debug-{stamp}.log")
    ips = local_ips()
    print("=" * 64)
    print(" Chiaki for Tizen debug log receiver")
    print(" Enter this in the TV app (Settings > Debug log to computer):")
    for ip in ips or ["<this computer's IP address>"]:
        print(f"     {ip}")
    print(f" Listening on UDP port {PORT}. Saving to:")
    print(f"     {path}")
    print(" If nothing arrives, allow Python through your firewall.")
    print("=" * 64, flush=True)

    # Self-test: send a packet to each LAN address. If these show up, the
    # receiver and firewall are fine and any problem is on the TV/network side.
    for ip in ips:
        try:
            t = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            t.sendto(f"[self-test] receiver reachable at {ip}".encode(), (ip, PORT))
            t.close()
        except OSError as e:
            print(f"[self-test] could not send to {ip}: {e}")

    with open(path, "a", encoding="utf-8") as f:
        try:
            while True:
                data, addr = sock.recvfrom(2048)
                line = data.decode("utf-8", "replace").rstrip("\n")
                print(line, flush=True)
                f.write(line + "\n")
                f.flush()
        except KeyboardInterrupt:
            print(f"\nStopped. Log saved to {path}")


if __name__ == "__main__":
    main()
