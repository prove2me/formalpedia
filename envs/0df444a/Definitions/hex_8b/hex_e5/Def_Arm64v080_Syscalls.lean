-- Prove2me | Definitions.hex_8b.hex_e5.Def_Arm64v080_Syscalls
-- name    : Arm64v080_Syscalls
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-10T23:12:52.826711+00:00
-- url     : https://prove2.me/theorems/8be511bb-5a88-5116-8eed-b05ccf49fa5c
-- title:
--   Arm64.Trusted.Syscalls (v0.80.0) — Linux AArch64 Syscall Families Umbrella
-- statement:
--   Part of DeepMind's Lean model of AArch64 Linux user processes, `Arm64.Trusted`, version 0.80.0 (google-deepmind/code-verification at commit 72cffaefbd014bdc9dea1765251eb851cf02914a, Apache License 2.0): the module [Arm64/Trusted/Syscalls.lean](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Syscalls.lean), published as a definitions bundle with its Lean namespace (`Arm64`) and names unchanged, beside the earlier version's bundles (`Def_Arm64_*`, commit 8c8d371f), so a development imports one version. It differs from upstream only as the "MODIFIED for prove2.me" notice after its license header states. Upstream builds with Lean v4.35.0; with no further change these bundles elaborate on prove2.me's v4.33.1. After elaboration on both, the types of all 5,153 constants the two sides share are identical ([compare_consts.py](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/tools/compare_consts.py)); the values differ only in compiler-generated constants and in seven definitions, five where `==` on `Int` or `Fin` goes through a different decidable-equality `BEq` instance and two where a binder name differs (the [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/README.md), section "Later upstream versions"). The module docstring is upstream's.
-- source:
--   Google DeepMind, code-verification (Arm64.Trusted, arm64-semantics v0.80.0), Apache License 2.0, commit 72cffaefbd014bdc9dea1765251eb851cf02914a, module Arm64/Trusted/Syscalls.lean, https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Syscalls.lean

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted/Syscalls.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
No other change.
-/

module

public import Definitions.hex_53.hex_ad.Def_Arm64v080_Linux_Program
public import Definitions.hex_19.hex_b3.Def_Arm64v080_Syscalls_Include_Uapi
public import Definitions.hex_fa.hex_58.Def_Arm64v080_Syscalls_Stdio
public import Definitions.hex_e3.hex_fa.Def_Arm64v080_Syscalls_FileIo
public import Definitions.hex_b6.hex_61.Def_Arm64v080_Syscalls_Fs_Select
public import Definitions.hex_bc.hex_a4.Def_Arm64v080_Syscalls_Alloc
public import Definitions.hex_2d.hex_2a.Def_Arm64v080_Syscalls_Kernel_Signal
public import Definitions.hex_31.hex_6e.Def_Arm64v080_Syscalls_Kernel_Time
public import Definitions.hex_d7.hex_95.Def_Arm64v080_Syscalls_Drivers_Random
public import Definitions.hex_33.hex_30.Def_Arm64v080_Syscalls_Kernel_Sys

/-!
# Linux AArch64 Syscall Families Umbrella (`Arm64.Trusted.Syscalls`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Purpose & Key Exports**: Re-exports the modular Linux AArch64 syscall families under
  `Arm64/Trusted/Syscalls/` (`Include/Uapi`, `Stdio`, `FileIo`, `Fs/Select`, `Alloc`,
  `Kernel/Signal`, `Kernel/Time`, `Drivers/Random`, `Kernel/Sys`) and defines the empty bundle
  `Syscall.none`, the full 32-entry dispatch table `Syscall.standardTable`, and `Syscall.standard`.
- **When to read**: Read `Arm64/Trusted/Syscalls/README.md` to pick the minimal bundle for a
  specification (`Syscall.none`, `Syscall.stdioCli`, `Syscall.fileIo`, ...) so unused syscall families
  stay outside the theorem statement's transitive constant closure.
-/

@[expose] public section

namespace Arm64

namespace Syscall

/-- Empty dispatch table: every `SVC #0` fails closed with `.Exception "unmodeled syscall (svc)"`. -/
def none : SyscallRel := dispatch []

/-- Complete 32-syscall Linux AArch64 dispatch table combining all modeled families. -/
def standardTable : List (BitVec 64 × SyscallRel) :=
  stdioTable ++ fileIoOnlyTable ++ pollTable ++ allocTable ++ signalsTable ++ timeTable ++ randomTable ++ miscTable

/-- Full modeled Linux AArch64 syscall relation (`32` syscalls across `Stdio`, `FileIo`, `Poll`,
    `Alloc`, `Signals`, `Time`, `Random`, and `Misc`). -/
def standard : SyscallRel := dispatch standardTable

end Syscall

/-- Default Linux hook-free `Program` configured with relational `Syscall.standard`. -/
def Program.linux : Program := CpuProgram.ofSvc Syscall.standard

end Arm64


