-- Prove2me | Definitions.hex_2e.hex_b3.Def_Arm64v080
-- name    : Arm64v080
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-10T23:13:21.692555+00:00
-- url     : https://prove2.me/theorems/2eb3a8f2-2274-5a7b-83d8-fa4da01ceff3
-- title:
--   Arm64.Trusted (v0.80.0) — Trusted Computing Base Umbrella
-- statement:
--   Part of DeepMind's Lean model of AArch64 Linux user processes, `Arm64.Trusted`, version 0.80.0 (google-deepmind/code-verification at commit 72cffaefbd014bdc9dea1765251eb851cf02914a, Apache License 2.0): the module [Arm64/Trusted.lean](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted.lean), published as a definitions bundle with its Lean namespace (`Arm64`) and names unchanged, beside the earlier version's bundles (`Def_Arm64_*`, commit 8c8d371f), so a development imports one version. It differs from upstream only as the "MODIFIED for prove2.me" notice after its license header states. Upstream builds with Lean v4.35.0; with no further change these bundles elaborate on prove2.me's v4.33.1. After elaboration on both, the types of all 5,153 constants the two sides share are identical ([compare_consts.py](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/tools/compare_consts.py)); the values differ only in compiler-generated constants and in seven definitions, five where `==` on `Int` or `Fin` goes through a different decidable-equality `BEq` instance and two where a binder name differs (the [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/README.md), section "Later upstream versions"). The module docstring is upstream's.
-- source:
--   Google DeepMind, code-verification (Arm64.Trusted, arm64-semantics v0.80.0), Apache License 2.0, commit 72cffaefbd014bdc9dea1765251eb851cf02914a, module Arm64/Trusted.lean, https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted.lean

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
Also removed `import Arm64.Trusted.Surface.Ascii` (Surface syntax layer, not published).
No other change.
-/

module

-- Layer 0 (`Arm64/Trusted/Pure/`): pure bitvector, byte-encoding, alignment, and ASCII definitions (`D10.A`)
public import Definitions.hex_83.hex_95.Def_Arm64v080_Pure

-- Layer 1 (`Arm64/Trusted/ISA/`, `Linux/`, & `Syscalls/`): pure AArch64 ISA and Linux OS/syscall semantics
public import Definitions.hex_a2.hex_11.Def_Arm64v080_ISA
public import Definitions.hex_80.hex_e8.Def_Arm64v080_Linux_State
public import Definitions.hex_53.hex_ad.Def_Arm64v080_Linux_Program
public import Definitions.hex_8b.hex_e5.Def_Arm64v080_Syscalls

-- Layer 2 (`Arm64/Trusted/Spec/AsciiNum`): text helpers for CLI process specifications
public import Definitions.hex_5d.hex_da.Def_Arm64v080_Spec_AsciiNum

-- Layer 3 (`Arm64/Trusted/Surface/`): ASCII literal helpers (`ascii!`, `asciic!`, `asciiCode!`)

/-!
# `Arm64.Trusted`: Trusted Computing Base Umbrella (`Role::Spec`)

- **Layer / Role**: Trusted Computing Base (`Lib::Arm64`, `Role::Spec`, definitions only,
  0 theorems). Everything under `Arm64/Trusted/` is trusted; nothing here may import
  `ProofLib`, `Arm64.Testing`, or `CaseStudies`.
- **Purpose & Key Exports**: Re-exports `Arm64/Trusted/ISA/`, `Arm64/Trusted/Syscalls/`,
  `Arm64/Trusted/Spec/AsciiNum`, and `Arm64/Trusted/Surface/Ascii`
  (zero trusted program logic per `D3.A`).
  `Arm64.Trusted.Surface.IncludeBytes` and `Arm64.Trusted.Surface.FileBytes` (re-exported by
  `Arm64.Trusted.Process`) are imported only by binary/object specifications.
-/

public section


