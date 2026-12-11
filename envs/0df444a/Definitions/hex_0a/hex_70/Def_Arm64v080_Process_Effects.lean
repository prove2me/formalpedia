-- Prove2me | Definitions.hex_0a.hex_70.Def_Arm64v080_Process_Effects
-- name    : Arm64v080_Process_Effects
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-10T23:14:49.202855+00:00
-- url     : https://prove2.me/theorems/0a70f7ca-e17d-5b9f-a510-b5b34f284b43
-- title:
--   Arm64.Trusted.Process.Effects (v0.80.0) — Relational Whole-Binary Effect-Trace Specifications
-- statement:
--   Part of DeepMind's Lean model of AArch64 Linux user processes, `Arm64.Trusted`, version 0.80.0 (google-deepmind/code-verification at commit 72cffaefbd014bdc9dea1765251eb851cf02914a, Apache License 2.0): the module [Arm64/Trusted/Process/Effects.lean](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Process/Effects.lean), published as a definitions bundle with its Lean namespace (`Arm64`) and names unchanged, beside the earlier version's bundles (`Def_Arm64_*`, commit 8c8d371f), so a development imports one version. It differs from upstream only as the "MODIFIED for prove2.me" notice after its license header states. Upstream builds with Lean v4.35.0; with no further change these bundles elaborate on prove2.me's v4.33.1. After elaboration on both, the types of all 5,153 constants the two sides share are identical ([compare_consts.py](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/tools/compare_consts.py)); the values differ only in compiler-generated constants and in seven definitions, five where `==` on `Int` or `Fin` goes through a different decidable-equality `BEq` instance and two where a binder name differs (the [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/e23def63ab61bb7d41b42814eac27988f7b4a30e/README.md), section "Later upstream versions"). The module docstring is upstream's.
-- source:
--   Google DeepMind, code-verification (Arm64.Trusted, arm64-semantics v0.80.0), Apache License 2.0, commit 72cffaefbd014bdc9dea1765251eb851cf02914a, module Arm64/Trusted/Process/Effects.lean, https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/Process/Effects.lean

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's `Arm64.Trusted`, upstream
google-deepmind/code-verification commit 72cffaef, file `Arm64/Trusted/Process/Effects.lean`):
every import of `Arm64.Trusted.<M>` renamed to the bundle `Definitions.Def_Arm64v080_<M>`.
No other change.
-/

module

public import Definitions.hex_86.hex_10.Def_Arm64v080_Process_Semantics

/-!
# Relational Whole-Binary Effect-Trace Specifications (`Arm64.Trusted.Process.Effects`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems). Imports **only** `Arm64.Trusted.Process.Semantics`.
- **Purpose**: Minimal relational whole-binary specifications over `ProcessRunsTo` and
  `ProcessExitsWithTrace` (single-run trace bounds use `ElfRunsTo ... (tracePost := ...)` directly):
  - `ElfConstantTime` (`ctTraceEquiv tr₁ tr₂` on equal public views, failing closed on `.varTime`),
  - `ElfSyscallEquiv` (`syscallTrace trA = syscallTrace trB` + equal process outcomes).
-/

set_option autoImplicit false

@[expose] public section

namespace Arm64.Process

open Arm64

/-- Whole-binary constant-time noninterference: every valid input terminates safely, and any two
    valid inputs with equal public view (`pub i₁ = pub i₂`) emit constant-time-equivalent traces
    (`ctTraceEquiv tr₁ tr₂`: zero `.varTime` events and identical known `ctTrace?` projections). -/
def ElfConstantTime {Pub : Type}
    (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (pub : ProcessInputs → Pub)
    (prog : Program := Program.pureMem) : Prop :=
  ∃ img,
    ElfImage.parse elfBytes = .ok img ∧
    (∀ inputs, pre inputs →
      ∃ s0, img.loadState inputs = .ok s0 ∧
        ProcessRunsTo prog s0 (fun _ => True)) ∧
    (∀ i₁ i₂ s0₁ s0₂ out₁ out₂ tr₁ tr₂,
      pre i₁ → pre i₂ → pub i₁ = pub i₂ →
      img.loadState i₁ = .ok s0₁ → ProcessExitsWithTrace prog s0₁ out₁ tr₁ →
      img.loadState i₂ = .ok s0₂ → ProcessExitsWithTrace prog s0₂ out₂ tr₂ →
      ctTraceEquiv tr₁ tr₂)

/-- Whole-binary equivalence including external syscall behavior: on every input in `pre`, both
    binaries terminate safely with identical logical `syscallTrace`s and identical observable
    process outcomes. -/
def ElfSyscallEquiv
    (elfA elfB : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (prog : Program := Program.pureMem) : Prop :=
  ∃ imgA imgB,
    ElfImage.parse elfA = .ok imgA ∧
    ElfImage.parse elfB = .ok imgB ∧
    ∀ inputs, pre inputs →
      ∃ s0A s0B,
        imgA.loadState inputs = .ok s0A ∧
        imgB.loadState inputs = .ok s0B ∧
        ProcessRunsTo prog s0A (fun _ => True) ∧
        ProcessRunsTo prog s0B (fun _ => True) ∧
        ∀ outA trA outB trB,
          ProcessExitsWithTrace prog s0A outA trA →
          ProcessExitsWithTrace prog s0B outB trB →
          syscallTrace trA = syscallTrace trB ∧
          outA.exitCode = outB.exitCode ∧
          outA.signal = outB.signal ∧
          outA.stdout = outB.stdout ∧
          outA.stderr = outB.stderr ∧
          outA.fs.entries = outB.fs.entries

end Arm64.Process

end


