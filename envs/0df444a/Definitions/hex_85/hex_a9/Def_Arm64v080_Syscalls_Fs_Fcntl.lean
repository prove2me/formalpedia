-- Prove2me | Definitions.hex_85.hex_a9.Def_Arm64v080_Syscalls_Fs_Fcntl
-- name    : Arm64v080_Syscalls_Fs_Fcntl
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-10T23:09:26.901693+00:00
-- url     : https://prove2.me/theorems/85a95c6d-5fdc-584c-a0b9-c66afd7bf088
-- title:
--   Arm64.Trusted.Syscalls.Fs.Fcntl (v0.80.0) — Linux fcntl Syscall
-- statement:
--   Part of DeepMind's Lean model of AArch64 Linux user processes, `Arm64.Trusted`, version 0.80.0 (google-deepmind/code-verification at commit 72cffaefbd014bdc9dea1765251eb851cf02914a, Apache License 2.0): the module [Arm64/Trusted/Syscalls/Fs/Fcntl.lean](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Syscalls/Fs/Fcntl.lean), published as a definitions bundle with its Lean namespace (`Arm64`) and names unchanged, beside the earlier version's bundles (`Def_Arm64_*`, commit 8c8d371f), so a development imports one version. It differs from upstream only as the "MODIFIED for prove2.me" notice after its license header states. Upstream builds with Lean v4.35.0; with no further change these bundles elaborate on prove2.me's v4.33.1. After elaboration on both, the types of all 5,153 constants the two sides share are identical ([compare_consts.py](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/tools/compare_consts.py)); the values differ only in compiler-generated constants and in seven definitions, five where `==` on `Int` or `Fin` goes through a different decidable-equality `BEq` instance and two where a binder name differs (the [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/README.md), section "Later upstream versions"). The module docstring is upstream's.
-- source:
--   Google DeepMind, code-verification (Arm64.Trusted, arm64-semantics v0.80.0), Apache License 2.0, commit 72cffaefbd014bdc9dea1765251eb851cf02914a, module Arm64/Trusted/Syscalls/Fs/Fcntl.lean, https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Syscalls/Fs/Fcntl.lean

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted/Syscalls/Fs/Fcntl.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
No other change.
-/

module

public import Definitions.hex_19.hex_b3.Def_Arm64v080_Syscalls_Include_Uapi

/-!
# Linux `fcntl` Syscall

Models the Linux AArch64 `fcntl` syscall (`__NR_fcntl = 25`, `fs/fcntl.c:590`,
`include/uapi/asm-generic/fcntl.h:111`) for `F_GETFD` (`1`) and `F_SETFD` (`2`, `FD_CLOEXEC = 1`).
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `fcntl` syscall number (`__NR_fcntl = 25`, `include/uapi/asm-generic/unistd.h:99`). -/
def SYS_FCNTL : BitVec 64 := 25#64

/-- Linux `fcntl.h` commands `F_GETFD` (`1`) and `F_SETFD` (`2`). -/
def F_GETFD_W32     : BitVec 32 := 1#32
def F_SETFD_W32     : BitVec 32 := 2#32

/-- `fcntl(fd, cmd, arg)`: models `F_GETFD` (`1`) and `F_SETFD` (`2`, updating
    `FdEntry.cloexec := (arg &&& 1) != 0`) on open `.localFile` or `.localDir` descriptors, and
    faults on all other descriptor kinds or commands. -/
def execFcntl (s : State) : State :=
  let rawFd := s.readReg32 Reg.x0
  let cmd   := s.readReg32 Reg.x1
  let arg   := s.readReg64 Reg.x2
  withOpenFd s rawFd fun fd desc =>
    if !(desc.kind == .localFile || desc.kind == .localDir) then s.setStatus (.Exception "unmodeled non-file fd")
    else if cmd == F_GETFD_W32 then
      (s.writeReg64 Reg.x0 (if desc.cloexec then 1#64 else 0#64)).advancePC
    else if cmd == F_SETFD_W32 then
      let fs' := s.fs.setFd fd (some { desc with cloexec := (arg &&& 1#64) != 0#64 })
      ((s.setFs fs').writeReg64 Reg.x0 0#64).advancePC
    else s.setStatus (.Exception "unmodeled fcntl cmd")

end Arm64


