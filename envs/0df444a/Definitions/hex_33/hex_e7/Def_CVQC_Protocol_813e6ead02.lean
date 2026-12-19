-- Prove2me | Definitions.hex_33.hex_e7.Def_CVQC_Protocol_813e6ead02
-- name    : CVQC_Protocol_813e6ead02
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:06:44.002844+00:00
-- url     : https://prove2.me/theorems/33e782a7-8507-5250-8a01-582179f751c7
-- title:
--   Prepared Finish Placed
-- statement:
--   - **Prepared Finish Placed.** The finish effect on the original authenticated layout, with exactly the native interpreter work and the real verifier clock.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolPreparedFinishPlaced](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparedFinishPlaced.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparedFinishPlaced.lean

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

import Definitions.hex_2c.hex_b8.Def_CVQC_Protocol_c1decd2f3c
import Definitions.hex_bd.hex_6e.Def_CVQC_TargetCircuit_01288f33c6



set_option autoImplicit false
set_option maxHeartbeats 1850000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript _root_.QSampVerif.NativeEvalProgram NativeProgramEncoding
open TriorthogonalCCZ NativeRoundSerializer
open scoped Matrix Classical
attribute [local irreducible] protocolScale

/-- The finish effect on the original authenticated layout, with exactly
the native interpreter work and the real verifier clock. -/
def ProtocolNativePreparedFinishSpec
    (S : QFHEScheme) (b : ℕ) (front V : ClassicalVerifier)
    (suffix offset physicalBase : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (Pprep : ℕ → TargetCircuit → Prover) {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)] : Prop :=
  ∀ (lam : ℕ) (C : TargetCircuit) (referenceTape : Str) (r : ℕ) (event : Finset Str) (raw : Transcript → List Str),
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let prep := Pprep lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let rounds := protocolThroughTargetRounds lam C
    let base := (physicalBase x).length
    let width := mbqcPlanVertices plans
    let bounds := sharedEvalBounds M prep.n gates reports
    let honest := appendSharedPipeline M.toTM2ComputableAux prep.appendDisclosure bounds rfl rounds
    ∀ fit : base+width ≤ prep.n,
      ProtocolPreparedFinishWitness S p front V x (referenceTape.drop sourceBits) honest
        (front.rounds x+1) rounds (r := r) (wireOffset base fit)
        (fun ψ => appendZeroState ψ (rounds*(bounds.width M.toTM2ComputableAux-prep.n))) event raw

theorem protocolNativePreparedFinishSpec_of_compact
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource physicalBase : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {Pprep : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCallbacks : ProtocolPreparedLabelSuffixCallbacks S b front V suffix offset family)
    {decode : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (hPrep : ∀ lam C, (Pprep lam C).steps.length = front.rounds (commonInput lam C))
    (hClock : ∀ lam C, V.rounds (commonInput lam C) = front.rounds (commonInput lam C)+1+protocolThroughTargetRounds lam C)
    (hSpec : ∀ lam C, ProtocolEvalCommandSpecWith V lam C (front.rounds (commonInput lam C)+1) (Pprep lam C).n
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
      (fun tape _ _ cmd => ProtocolPreparationPlaced offset physicalBase lam C tape cmd))
    (hDecoder : ∀ (n g m : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      decode (evalProgram n g m E hFit) = rawEvalProgram n g m E hFit) :
    ProtocolNativePreparedFinishSpec S b front V suffix offset physicalBase family Pprep M := by
  intro lam C referenceTape r event raw x boundary plans p N sourceBits prep gates reports rounds base width bounds honest fit
  have hPrepLen : prep.appendDisclosure.steps.length = front.rounds x+1 := by
    rw [Prover.appendDisclosure_rounds]
    exact congrArg (·+1) (hPrep lam C)
  have hTail (tape : Str) : tape.drop sourceBits = referenceTape.drop sourceBits →
      protocolRosterPlansFromTape lam C boundary tape = plans := by
    intro hTape
    have hSource : sourceBits ≤ boundary := hFront.sourceCoins_le_preparationOffset lam C referenceTape
    exact protocolRosterPlansFromTape_eq_of_drop lam C sourceBits boundary tape referenceTape hSource hTape
  have hCommands : ProtocolEvalCommandSpecWith V lam C (front.rounds x+1) prep.n gates reports
      (fun tape _ _ cmd => tape.drop sourceBits = referenceTape.drop sourceBits → cmd.PlacedOn (wireOffset base fit)) := by
    intro tape tr k _ hLen hFirst hEnd hPass
    obtain ⟨cmd,hCount,hWord,hPlaced⟩ := hSpec lam C tape tr k hLen hFirst hEnd hPass
    refine ⟨cmd,hCount,hWord,?_⟩
    intro hTape
    have hWidth := congrArg mbqcPlanVertices (hTail tape hTape)
    obtain ⟨hFits,hPlaced⟩ := hPlaced
    exact SharedEvalCommand.PlacedOn.wireOffset_congr (by rfl) hWidth cmd hFits fit hPlaced
  exact exists_protocolPreparedFinishEffect hFront hCallbacks M lam C referenceTape prep.appendDisclosure
    gates reports rounds (r := r) (wireOffset base fit) event raw hDecoder hPrepLen (hClock lam C) hCommands

end QSampVerif.HNTest.NativeMeasurement


