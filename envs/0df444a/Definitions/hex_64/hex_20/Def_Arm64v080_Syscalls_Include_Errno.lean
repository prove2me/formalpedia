-- Prove2me | Definitions.hex_64.hex_20.Def_Arm64v080_Syscalls_Include_Errno
-- name    : Arm64v080_Syscalls_Include_Errno
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-10T23:07:14.594826+00:00
-- url     : https://prove2.me/theorems/64205bef-c0e7-5bb2-89b3-430610f844a9
-- title:
--   Arm64.Trusted.Syscalls.Include.Errno (v0.80.0) — Linux UAPI Error Numbers
-- statement:
--   Part of DeepMind's Lean model of AArch64 Linux user processes, `Arm64.Trusted`, version 0.80.0 (google-deepmind/code-verification at commit 72cffaefbd014bdc9dea1765251eb851cf02914a, Apache License 2.0): the module [Arm64/Trusted/Syscalls/Include/Errno.lean](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Syscalls/Include/Errno.lean), published as a definitions bundle with its Lean namespace (`Arm64`) and names unchanged, beside the earlier version's bundles (`Def_Arm64_*`, commit 8c8d371f), so a development imports one version. It differs from upstream only as the "MODIFIED for prove2.me" notice after its license header states. Upstream builds with Lean v4.35.0; with no further change these bundles elaborate on prove2.me's v4.33.1. After elaboration on both, the types of all 5,153 constants the two sides share are identical ([compare_consts.py](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/tools/compare_consts.py)); the values differ only in compiler-generated constants and in seven definitions, five where `==` on `Int` or `Fin` goes through a different decidable-equality `BEq` instance and two where a binder name differs (the [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/README.md), section "Later upstream versions"). The module docstring is upstream's.
-- source:
--   Google DeepMind, code-verification (Arm64.Trusted, arm64-semantics v0.80.0), Apache License 2.0, commit 72cffaefbd014bdc9dea1765251eb851cf02914a, module Arm64/Trusted/Syscalls/Include/Errno.lean, https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Syscalls/Include/Errno.lean

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted/Syscalls/Include/Errno.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
No other change.
-/

module

public import Definitions.hex_80.hex_e8.Def_Arm64v080_Linux_State

/-!
# Linux UAPI Error Numbers

Linux AArch64 errno constants from `include/uapi/asm-generic/errno-base.h` (`EPERM = 1` ..
`ENOTTY = 25`, `EFAULT_RET = -14`) and `include/uapi/asm-generic/errno.h` (`ENAMETOOLONG = 36`).
-/

@[expose] public section

namespace Arm64

/-- Linux `EPERM` (`1`, `include/uapi/asm-generic/errno-base.h`). -/
def EPERM        : BitVec 64 := 1#64
def ENOENT       : BitVec 64 := 2#64
def ESRCH        : BitVec 64 := 3#64
def ENXIO        : BitVec 64 := 6#64
def EBADF        : BitVec 64 := 9#64
def ENOMEM       : BitVec 64 := 12#64
def EEXIST       : BitVec 64 := 17#64
def ENOTDIR      : BitVec 64 := 20#64
def EISDIR       : BitVec 64 := 21#64
def EINVAL       : BitVec 64 := 22#64
def EMFILE       : BitVec 64 := 24#64
def ENOTTY       : BitVec 64 := 25#64
def ENAMETOOLONG : BitVec 64 := 36#64

/-- Linux `-EFAULT` error return (`-14`, `include/uapi/asm-generic/errno-base.h:18`). -/
def EFAULT_RET : BitVec 64 := -14#64

end Arm64


