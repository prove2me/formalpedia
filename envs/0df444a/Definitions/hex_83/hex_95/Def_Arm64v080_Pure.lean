-- Prove2me | Definitions.hex_83.hex_95.Def_Arm64v080_Pure
-- name    : Arm64v080_Pure
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-10T23:03:49.490224+00:00
-- url     : https://prove2.me/theorems/8395f2a1-2425-5100-add7-5e249a2ce436
-- title:
--   Arm64.Trusted.Pure (v0.80.0) — Trusted Pure Definitions Umbrella
-- statement:
--   Part of DeepMind's Lean model of AArch64 Linux user processes, `Arm64.Trusted`, version 0.80.0 (google-deepmind/code-verification at commit 72cffaefbd014bdc9dea1765251eb851cf02914a, Apache License 2.0): the module [Arm64/Trusted/Pure.lean](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Pure.lean), published as a definitions bundle with its Lean namespace (`Arm64`) and names unchanged, beside the earlier version's bundles (`Def_Arm64_*`, commit 8c8d371f), so a development imports one version. It differs from upstream only as the "MODIFIED for prove2.me" notice after its license header states. Upstream builds with Lean v4.35.0; with no further change these bundles elaborate on prove2.me's v4.33.1. After elaboration on both, the types of all 5,153 constants the two sides share are identical ([compare_consts.py](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/tools/compare_consts.py)); the values differ only in compiler-generated constants and in seven definitions, five where `==` on `Int` or `Fin` goes through a different decidable-equality `BEq` instance and two where a binder name differs (the [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/README.md), section "Later upstream versions"). The module docstring is upstream's.
-- source:
--   Google DeepMind, code-verification (Arm64.Trusted, arm64-semantics v0.80.0), Apache License 2.0, commit 72cffaefbd014bdc9dea1765251eb851cf02914a, module Arm64/Trusted/Pure.lean, https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Pure.lean

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted/Pure.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
No other change.
-/

module

public import Definitions.hex_6b.hex_e8.Def_Arm64v080_Pure_Align
public import Definitions.hex_f2.hex_3e.Def_Arm64v080_Pure_Bytes
public import Definitions.hex_21.hex_e0.Def_Arm64v080_Pure_Ascii

/-!
# Trusted Pure Definitions Umbrella (`Arm64.Trusted.Pure`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `Init`-only barrel module,
  0 theorems).
- **Purpose**: Re-exports pure bitvector/word, byte-encoding, alignment, and ASCII definitions from
  the trusted semantics that untrusted `Proofs/Pure/` and `ProofLib/Pure/` modules may reference
  without importing AArch64 ISA/Process state or program logic (`D10.A`).
-/

@[expose] public section


