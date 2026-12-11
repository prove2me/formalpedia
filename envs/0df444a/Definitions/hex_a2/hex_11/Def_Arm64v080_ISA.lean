-- Prove2me | Definitions.hex_a2.hex_11.Def_Arm64v080_ISA
-- name    : Arm64v080_ISA
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-10T23:06:25.313416+00:00
-- url     : https://prove2.me/theorems/a211b34b-9b71-5c53-9e92-ad2e98aaf109
-- title:
--   Arm64.Trusted.ISA (v0.80.0) — Pure Architectural AArch64 ISA Umbrella
-- statement:
--   Part of DeepMind's Lean model of AArch64 Linux user processes, `Arm64.Trusted`, version 0.80.0 (google-deepmind/code-verification at commit 72cffaefbd014bdc9dea1765251eb851cf02914a, Apache License 2.0): the module [Arm64/Trusted/ISA.lean](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/ISA.lean), published as a definitions bundle with its Lean namespace (`Arm64`) and names unchanged, beside the earlier version's bundles (`Def_Arm64_*`, commit 8c8d371f), so a development imports one version. It differs from upstream only as the "MODIFIED for prove2.me" notice after its license header states. Upstream builds with Lean v4.35.0; with no further change these bundles elaborate on prove2.me's v4.33.1. After elaboration on both, the types of all 5,153 constants the two sides share are identical ([compare_consts.py](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/tools/compare_consts.py)); the values differ only in compiler-generated constants and in seven definitions, five where `==` on `Int` or `Fin` goes through a different decidable-equality `BEq` instance and two where a binder name differs (the [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/README.md), section "Later upstream versions"). The module docstring is upstream's.
-- source:
--   Google DeepMind, code-verification (Arm64.Trusted, arm64-semantics v0.80.0), Apache License 2.0, commit 72cffaefbd014bdc9dea1765251eb851cf02914a, module Arm64/Trusted/ISA.lean, https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/ISA.lean

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted/ISA.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
No other change.
-/

module

public import Definitions.hex_57.hex_fe.Def_Arm64v080_ISA_Syntax
public import Definitions.hex_a1.hex_2a.Def_Arm64v080_ISA_Decode
public import Definitions.hex_42.hex_17.Def_Arm64v080_ISA_Memory
public import Definitions.hex_65.hex_b7.Def_Arm64v080_ISA_State
public import Definitions.hex_42.hex_32.Def_Arm64v080_ISA_Float
public import Definitions.hex_d5.hex_f7.Def_Arm64v080_ISA_SimdFp
public import Definitions.hex_13.hex_4b.Def_Arm64v080_ISA_Eval
public import Definitions.hex_a4.hex_62.Def_Arm64v080_ISA_Semantics

/-!
# Pure Architectural AArch64 ISA Umbrella (`Arm64.Trusted.ISA`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems, 0 Linux syscall or OS-state imports).
- **Purpose & Key Exports**: Re-exports the OS-independent AArch64 A64 instruction syntax, decoder,
  3-bit `(r, w, x)` virtual memory (`Perm`, `VmMeta`, `Mem`), architectural CPU state (`CpuState`),
  IEEE-754 scalar floating-point semantics, single-instruction evaluator (`execInstPure`), and
  small-step operational semantics (`CpuProgram`, `Step`, `Steps`, `StepsUntil`).
-/

public section


