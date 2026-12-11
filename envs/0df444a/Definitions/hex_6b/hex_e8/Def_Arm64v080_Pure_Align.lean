-- Prove2me | Definitions.hex_6b.hex_e8.Def_Arm64v080_Pure_Align
-- name    : Arm64v080_Pure_Align
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-10T23:03:16.825325+00:00
-- url     : https://prove2.me/theorems/6be81950-4b99-55af-8472-95c596aa3c99
-- title:
--   Arm64.Trusted.Pure.Align (v0.80.0) — Trusted Pure Page and Alignment Definitions
-- statement:
--   Part of DeepMind's Lean model of AArch64 Linux user processes, `Arm64.Trusted`, version 0.80.0 (google-deepmind/code-verification at commit 72cffaefbd014bdc9dea1765251eb851cf02914a, Apache License 2.0): the module [Arm64/Trusted/Pure/Align.lean](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Pure/Align.lean), published as a definitions bundle with its Lean namespace (`Arm64`) and names unchanged, beside the earlier version's bundles (`Def_Arm64_*`, commit 8c8d371f), so a development imports one version. It differs from upstream only as the "MODIFIED for prove2.me" notice after its license header states. Upstream builds with Lean v4.35.0; with no further change these bundles elaborate on prove2.me's v4.33.1. After elaboration on both, the types of all 5,153 constants the two sides share are identical ([compare_consts.py](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/tools/compare_consts.py)); the values differ only in compiler-generated constants and in seven definitions, five where `==` on `Int` or `Fin` goes through a different decidable-equality `BEq` instance and two where a binder name differs (the [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/README.md), section "Later upstream versions"). The module docstring is upstream's.
-- source:
--   Google DeepMind, code-verification (Arm64.Trusted, arm64-semantics v0.80.0), Apache License 2.0, commit 72cffaefbd014bdc9dea1765251eb851cf02914a, module Arm64/Trusted/Pure/Align.lean, https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Pure/Align.lean

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted/Pure/Align.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
No other change.
-/

module

/-!
# Trusted Pure Page and Alignment Definitions (`Arm64.Trusted.Pure.Align`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `Init`-only pure definitions,
  0 theorems). Safe for import by untrusted `Proofs/Pure/` modules (`D10.A`).
- **Purpose & Key Exports**: AArch64 4 KiB page constants and alignment operations (`Obj.pageSize`,
  `Obj.pageOf`, `Obj.lo12Of`, `Process.pageAlignDown`, `Process.pageAlignUp`, `Process.alignUp16`).
-/

@[expose] public section

namespace Arm64.Obj

/-- Page size (4096 bytes on AArch64). -/
def pageSize : Nat := 4096

/-- Page address (`x & ~0xfff`), clearing the low 12 bits. -/
def pageOf (x : BitVec 64) : BitVec 64 := x &&& 0xfffffffffffff000#64

/-- Intra-page 12-bit offset (`x & 0xfff`). -/
def lo12Of (x : BitVec 64) : BitVec 64 := x &&& 0xfff#64

end Arm64.Obj

namespace Arm64.Process

/-- Round `n` down to a multiple of `Obj.pageSize` (`4096`). -/
def pageAlignDown (n : Nat) : Nat :=
  (n / Obj.pageSize) * Obj.pageSize

/-- Round `n` up to a multiple of `Obj.pageSize` (`4096`). -/
def pageAlignUp (n : Nat) : Nat :=
  ((n + (Obj.pageSize - 1)) / Obj.pageSize) * Obj.pageSize

/-- Round `n` up to a multiple of `16`. -/
def alignUp16 (n : Nat) : Nat :=
  ((n + 15) / 16) * 16

end Arm64.Process


