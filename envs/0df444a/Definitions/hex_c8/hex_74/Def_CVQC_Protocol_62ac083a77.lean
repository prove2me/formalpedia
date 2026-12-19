-- Prove2me | Definitions.hex_c8.hex_74.Def_CVQC_Protocol_62ac083a77
-- name    : CVQC_Protocol_62ac083a77
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T03:00:08.07977+00:00
-- url     : https://prove2.me/theorems/c874187d-bcc8-5ea6-8896-2dcdf3e3b402
-- title:
--   Honest Forest Spec
-- statement:
--   The original distillation and target continuation on the authenticated forest, with the same literal disclosure boundary and private tape.
--
--   The corresponding formal source is [Lem_QSampVerif_ProtocolHonestForestSpec](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolHonestForestSpec.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolHonestForestSpec.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_7c.hex_aa.Def_CVQC_ProtocolOriginalCCZReportContinuation
import Definitions.hex_b9.hex_92.Def_CVQC_ProtocolCanonicalOriginalForest


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolHonestForestSpec


set_option autoImplicit false
set_option maxRecDepth 10000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript QSampVerif.NativeEvalProgram TriorthogonalCCZ
open Distillation RealCompilerLayout
open scoped Classical

attribute [local irreducible] protocolScale

noncomputable section

/-- The original distillation and target continuation on the authenticated
forest, with the same literal disclosure boundary and private tape. -/
def ProtocolHonestForestOutputLaw (S : QFHEScheme) (p : RSPPublicSetup) (front V : ClassicalVerifier)
    (lam : ℕ) (C : TargetCircuit) (boundary base : ℕ) (later : Str)
    {ambient : ℕ} (Q : Prover) (rounds : ℕ) (embed : QState ambient → QState Q.n) : Prop :=
  let x := commonInput lam C
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := protocolCoinPrecision μ
  let jobs := protocolPreparationJobs lam C
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  let w := N*rspAttemptCoinWidth S p.security p.depth p.bits
  let start := 2*N+1
  ∀ tape (history : Transcript), tape.drop w = later → history.length = front.rounds x+1 →
    (front.output (front.view x tape (history.take (front.rounds x)))).isSome = true →
    ∃ R : FourRosterReplay v depth bits base ambient start (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
      (protocolPrivatePermutation lam C boundary tape) jobs (protocolPreparationRunTapes lam C boundary tape)
      (protocolCCZRecordedKeys S V lam C boundary tape history p),
      ∀ ref : ({i : Fin ambient // i ∉ Set.range R.originalWirePlacement} → Bool) → ℂ,
        let φ := fourForestState R.originalWirePlacement R.originalColumns ref
        ∀ sample : Option Str,
          runFrom (adaptiveParty (fun q => (V.next (V.view x tape q)).take (V.msgBound x))
            (fun q => V.output (V.view x tape q))) Q sample (front.rounds x+1) rounds history (embed φ) =
            bornWeight (embed φ) * compiledTargetLaw lam C sample

/-- The original full actor starts evaluation on the authenticated
preparation forest after the literal disclosure message. -/
def ProtocolNativeHonestForestLaw {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (_hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (physicalBase : Str → Str) (Pprep : ℕ → TargetCircuit → Prover)
    {decode : Str → Str} (D : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (D.tm.Γ k)]
    (lam : ℕ) (C : TargetCircuit) : Prop :=
  ∀ referenceTape : Str,
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let later := referenceTape.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    let prep := Pprep lam C
    let rounds := protocolThroughTargetRounds lam C
    let bounds := sharedEvalBounds D prep.n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
    let Q := appendSharedPipeline D.toTM2ComputableAux prep.appendDisclosure bounds rfl rounds
    ProtocolHonestForestOutputLaw S p front V lam C boundary (physicalBase x).length later Q rounds
      (fun φ => appendZeroState φ (rounds*(bounds.width D.toTM2ComputableAux-bounds.data)))

end

end QSampVerif.HNTest.NativeMeasurement

end


