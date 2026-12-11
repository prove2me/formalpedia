-- Prove2me | Definitions.hex_fa.hex_58.Def_Arm64v080_Syscalls_Stdio
-- name    : Arm64v080_Syscalls_Stdio
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-10T23:08:50.474139+00:00
-- url     : https://prove2.me/theorems/fa58e8d4-67a0-5492-bd56-df42d7084e97
-- title:
--   Arm64.Trusted.Syscalls.Stdio (v0.80.0) — Standard I/O and Process Exit Syscalls
-- statement:
--   Part of DeepMind's Lean model of AArch64 Linux user processes, `Arm64.Trusted`, version 0.80.0 (google-deepmind/code-verification at commit 72cffaefbd014bdc9dea1765251eb851cf02914a, Apache License 2.0): the module [Arm64/Trusted/Syscalls/Stdio.lean](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Syscalls/Stdio.lean), published as a definitions bundle with its Lean namespace (`Arm64`) and names unchanged, beside the earlier version's bundles (`Def_Arm64_*`, commit 8c8d371f), so a development imports one version. It differs from upstream only as the "MODIFIED for prove2.me" notice after its license header states. Upstream builds with Lean v4.35.0; with no further change these bundles elaborate on prove2.me's v4.33.1. After elaboration on both, the types of all 5,153 constants the two sides share are identical ([compare_consts.py](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/tools/compare_consts.py)); the values differ only in compiler-generated constants and in seven definitions, five where `==` on `Int` or `Fin` goes through a different decidable-equality `BEq` instance and two where a binder name differs (the [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/README.md), section "Later upstream versions"). The module docstring is upstream's.
-- source:
--   Google DeepMind, code-verification (Arm64.Trusted, arm64-semantics v0.80.0), Apache License 2.0, commit 72cffaefbd014bdc9dea1765251eb851cf02914a, module Arm64/Trusted/Syscalls/Stdio.lean, https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Syscalls/Stdio.lean

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted/Syscalls/Stdio.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
No other change.
-/

module

public import Definitions.hex_19.hex_b3.Def_Arm64v080_Syscalls_Include_Uapi
public import Definitions.hex_e7.hex_14.Def_Arm64v080_Syscalls_Fs_ReadWrite
public import Definitions.hex_0b.hex_48.Def_Arm64v080_Syscalls_Fs_ReadWritev
public import Definitions.hex_21.hex_f1.Def_Arm64v080_Syscalls_Kernel_Exit

/-!
# Standard I/O and Process Exit Syscalls

Re-exports [`Fs/ReadWrite.lean`](Fs/ReadWrite.lean), [`Fs/ReadWritev.lean`](Fs/ReadWritev.lean),
and [`Kernel/Exit.lean`](Kernel/Exit.lean), and defines the syscall dispatch tables and bundles
`Syscall.stdioWrite` and `Syscall.stdioCli`.
-/

@[expose] public section

namespace Arm64

namespace Syscall

/-- Single-entry dispatch table for `write` (`64`) only. -/
def stdioWriteTable : List (BitVec 64 × SyscallRel) :=
  [(SYS_WRITE, SvcRel.ofFn execWrite)]

/-- Dispatch table for standard stream I/O and process termination (`read`, `write`, `readv`,
    `writev`, `exit`, `exit_group`). -/
def stdioTable : List (BitVec 64 × SyscallRel) :=
  [(SYS_READ, SvcRel.ofFn execRead),
   (SYS_WRITE, SvcRel.ofFn execWrite),
   (SYS_READV, SvcRel.ofFn execReadv),
   (SYS_WRITEV, SvcRel.ofFn execWritev),
   (SYS_EXIT, SvcRel.ofFn execExit),
   (SYS_EXIT_GROUP, SvcRel.ofFn execExit)]

/-- Bundle permitting only `write` (`64`). -/
def stdioWrite : SyscallRel := dispatch stdioWriteTable

/-- Bundle permitting `read` (`63`), `write` (`64`), `readv` (`65`), `writev` (`66`), `exit` (`93`),
    and `exit_group` (`94`). -/
def stdioCli : SyscallRel := dispatch stdioTable

end Syscall

end Arm64


