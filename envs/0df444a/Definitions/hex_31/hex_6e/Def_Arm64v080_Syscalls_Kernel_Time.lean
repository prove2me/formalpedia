-- Prove2me | Definitions.hex_31.hex_6e.Def_Arm64v080_Syscalls_Kernel_Time
-- name    : Arm64v080_Syscalls_Kernel_Time
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-10T23:12:01.240743+00:00
-- url     : https://prove2.me/theorems/316ed2a7-96e8-5b8c-ac20-2ac52752a3e1
-- title:
--   Arm64.Trusted.Syscalls.Kernel.Time (v0.80.0) — Clock and Time Syscalls
-- statement:
--   Part of DeepMind's Lean model of AArch64 Linux user processes, `Arm64.Trusted`, version 0.80.0 (google-deepmind/code-verification at commit 72cffaefbd014bdc9dea1765251eb851cf02914a, Apache License 2.0): the module [Arm64/Trusted/Syscalls/Kernel/Time.lean](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Syscalls/Kernel/Time.lean), published as a definitions bundle with its Lean namespace (`Arm64`) and names unchanged, beside the earlier version's bundles (`Def_Arm64_*`, commit 8c8d371f), so a development imports one version. It differs from upstream only as the "MODIFIED for prove2.me" notice after its license header states. Upstream builds with Lean v4.35.0; with no further change these bundles elaborate on prove2.me's v4.33.1. After elaboration on both, the types of all 5,153 constants the two sides share are identical ([compare_consts.py](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/tools/compare_consts.py)); the values differ only in compiler-generated constants and in seven definitions, five where `==` on `Int` or `Fin` goes through a different decidable-equality `BEq` instance and two where a binder name differs (the [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/README.md), section "Later upstream versions"). The module docstring is upstream's.
-- source:
--   Google DeepMind, code-verification (Arm64.Trusted, arm64-semantics v0.80.0), Apache License 2.0, commit 72cffaefbd014bdc9dea1765251eb851cf02914a, module Arm64/Trusted/Syscalls/Kernel/Time.lean, https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Syscalls/Kernel/Time.lean

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted/Syscalls/Kernel/Time.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
No other change.
-/

module

public import Definitions.hex_19.hex_b3.Def_Arm64v080_Syscalls_Include_Uapi

/-!
# Clock and Time Syscalls

Trusted model of the Linux AArch64 `clock_gettime` syscall (`kernel/time/posix-timers.c`,
`include/uapi/linux/time.h`), defining `SYS_CLOCK_GETTIME`, the 16-byte `struct timespec`
encoder `encodeTimespec`, and `execClockGettime`.
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `clock_gettime` syscall number (`__NR_clock_gettime = 113`, `include/uapi/asm-generic/unistd.h:318`, `kernel/time/posix-timers.c:1150`). -/
def SYS_CLOCK_GETTIME : BitVec 64 := 113#64

/-- 16-byte little-endian Linux AArch64 `struct timespec` (`tv_sec` at `+0`, `tv_nsec` at `+8`,
    matching `put_timespec64` in `kernel/time/time.c:89`). -/
def encodeTimespec (ts : Timespec) : List (BitVec 8) :=
  leBytes64 ts.sec ++ leBytes64 (BitVec.ofNat 64 ts.nsec.val)

/-- `clock_gettime(clk_id, tp)` (`__NR_clock_gettime = 113`, `kernel/time/posix-timers.c:1150`):
    models `SYSCALL_DEFINE2(clock_gettime, ...)` and the AArch64 vDSO `__kernel_clock_gettime`
    (`lib/vdso/gettimeofday.c`) for static POSIX clocks `0..7`
    (`CLOCK_REALTIME = 0`, `CLOCK_MONOTONIC = 1`, `CLOCK_PROCESS_CPUTIME_ID = 2`,
    `CLOCK_THREAD_CPUTIME_ID = 3`, `CLOCK_MONOTONIC_RAW = 4`, `CLOCK_REALTIME_COARSE = 5`,
    `CLOCK_MONOTONIC_COARSE = 6`, `CLOCK_BOOTTIME = 7`):
    - `[INTENTIONAL_SCOPE]`: if `clk.toNat > 7`, fails closed with
      `.Exception "unmodeled clock_gettime clockid"`;
    - if `!s.mem.canWrite tp 16`, returns `EFAULT_RET` (`-EFAULT`, matching `put_timespec64`
      `copy_to_user` in `kernel/time/time.c`; on loaded process states `[USER_VA_LIMIT, 2 ^ 64)` is
      unmapped, so `!s.mem.canWrite tp 16` also rejects `access_ok` overflows);
    - `[INTENTIONAL_OVERAPPROX]`: non-deterministically selects any normalized `ts : Timespec`,
      writes the 16-byte little-endian `struct timespec` (`encodeTimespec ts`), and returns `0`.
      No monotonicity is assumed across successive calls. -/
def execClockGettimeRel (s s' : State) : Prop :=
  let clk := s.readReg32 Reg.x0
  let tp  := s.readReg64 Reg.x1
  if clk.toNat > 7 then
    s' = s.setStatus (.Exception "unmodeled clock_gettime clockid")
  else if !s.mem.canWrite tp 16 then
    s' = (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
  else
    ∃ ts : Timespec,
      s' = ((s.setMem (s.mem.writeBytes tp (encodeTimespec ts))).writeReg64 Reg.x0 0#64).advancePC

namespace Syscall

/-- Dispatch table for POSIX clock queries (`clock_gettime`). -/
def timeTable : List (BitVec 64 × SyscallRel) :=
  [(SYS_CLOCK_GETTIME, execClockGettimeRel)]

/-- Syscall dispatch handler for `clock_gettime`. -/
def time : SyscallRel := dispatch timeTable

end Syscall

end Arm64


