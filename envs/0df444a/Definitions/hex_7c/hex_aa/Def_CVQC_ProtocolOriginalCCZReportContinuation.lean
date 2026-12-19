-- Prove2me | Definitions.hex_7c.hex_aa.Def_CVQC_ProtocolOriginalCCZReportContinuation
-- name    : CVQC_ProtocolOriginalCCZReportContinuation
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T02:54:32.227077+00:00
-- url     : https://prove2.me/theorems/7caa9e1b-7004-5443-8315-4141530148cb
-- title:
--   Original CCZ Report Continuation
-- statement:
--   The literal Section 10 report family starts just after Four and gadget decoration. Its original prepared core and completed-work mask are carried into the actual Section 11 continuation.
--
--   The corresponding formal source is [Lem_QSampVerif_ProtocolOriginalCCZReportContinuation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalCCZReportContinuation.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalCCZReportContinuation.lean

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

import Definitions.hex_0d.hex_0c.Def_CVQC_Protocol_70ef754643


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalCCZReportContinuation


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open QSampVerif.NativeEvalProgram RealCompilerLayout
open scoped Classical

attribute [local irreducible] protocolScale Fintype.equivFin

noncomputable section

private theorem cvqcPrivate1_sharedEval_workspace_after_carried {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (P : Prover) (gates reports rounds first : ℕ) :
    let d := (sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds
    ∀ (ψ : QState P.n) (carried : Qubits Q.n),
      (∀ j : Fin Q.n, P.n+first*d ≤ j.val → carried j = false) →
      ∀ i : Fin rounds, first ≤ i.val →
        (sharedEvalPlacement M P gates reports rounds i).WorkspaceZero M.toTM2ComputableAux
          (appendZeroState ψ (rounds*d) ∘ xorBits carried) := by
  intro d Q ψ carried hCarried i hi x hx j hj hj'
  have hStart : P.n+first*d ≤ j.val := (Nat.add_le_add_left (Nat.mul_le_mul_right d hi) P.n).trans hj
  have hZero := sharedEval_initialWorkspace M P gates reports rounds ψ i (xorBits carried x) hx j hj hj'
  change xor (x j) (carried j) = false at hZero
  rwa [hCarried j hStart,Bool.xor_false] at hZero

/-- The literal Section 10 report family starts just after Four and
gadget decoration. Its original prepared core and completed-work mask
are carried into the actual Section 11 continuation. -/
theorem runFrom_originalCCZThenTarget {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    {front V beforeCCZ prior : ClassicalVerifier} (Pprep : ℕ → TargetCircuit → Prover)
    {offset bank retained seed : Str → Str} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hActor : ProtocolTargetHonestContinuationSpec M V beforeCCZ prior Pprep offset bank retained seed split tracks)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      decode (evalProgram n g r E h) = rawEvalProgram n g r E h)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past : Transcript) :
    let x := commonInput lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let short := protocolFourAndGadgetRounds lam C
    let count := protocolCCZDistillationRounds lam C
    let rounds := protocolThroughTargetRounds lam C
    let P := (Pprep lam C).appendDisclosure
    let bounds := sharedEvalBounds M P.n gates reports
    let Q := appendSharedPipeline M.toTM2ComputableAux P bounds rfl rounds
    let d := bounds.width M.toTM2ComputableAux-P.n
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let answer (tr : Transcript) := V.output (V.view x tape tr)
    (Pprep lam C).steps.length = front.rounds x →
    prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C →
    past.length = front.rounds x+1+short →
    ∀ (ψ : QState P.n) (carried : Qubits Q.n)
      (valid : (Fin count → Qubits reports) → Prop)
      (record : (Fin count → Qubits reports) → Fin count → SharedEvalRecord P.n gates reports),
    let successor (raw : Fin count → Qubits reports) := (List.ofFn (record raw)).foldl sharedEvalCoreStep ψ
    let words (raw : Fin count → Qubits reports) (tr : Transcript) :=
      ∀ j : Fin count, (tr[past.length+j.val]?).map Prod.snd = some (List.ofFn (raw j))
    let initial : QState Q.n := appendZeroState ψ (rounds*d) ∘ xorBits carried
    (∀ j : Fin Q.n, j.val < P.n ∨ P.n+short*d ≤ j.val → carried j = false) →
    (∀ raw, valid raw → ∀ tr, past <+: tr → tr.length = past.length+count → words raw tr → ∀ j : Fin count,
      (record raw j).reply = raw j ∧ next (tr.take (past.length+j.val)) =
        evalProgram P.n gates reports (record raw j).circuit (record raw j).dataFits) →
    (∀ raw, valid raw → ∀ tr, past <+: tr → tr.length = past.length+count → words raw tr →
      OriginalTargetCoreInput V beforeCCZ prior offset bank retained seed split tracks lam C tape tr (successor raw)) →
    (∑ raw, if valid raw then bornWeight (successor raw) else 0) = bornWeight ψ →
    ∀ sample : Option Str, runFrom (adaptiveParty next answer) Q sample
      (P.steps.length+short) (count+(targetReadRounds lam C).length) past initial =
      bornWeight ψ * compiledTargetLaw lam C sample := by
  intro x gates reports short count rounds P bounds Q d next answer hPrep hClock hPast ψ carried valid record
    successor words initial hCarry hCommands hInput hMass sample
  have hPrepClock : P.steps.length = front.rounds x+1 := by rw [Prover.appendDisclosure_rounds,hPrep]
  have hCount : short+count = protocolThroughCCZRounds lam C := rfl
  have hHorizon : protocolThroughCCZRounds lam C ≤ rounds := Nat.le_add_right ..
  have hPrior : prior.rounds x = P.steps.length+protocolThroughCCZRounds lam C := hClock.trans (by rw [hPrepClock])
  have hReady := cvqcPrivate1_sharedEval_workspace_after_carried M P gates reports rounds short ψ carried
    (fun j hj => hCarry j (Or.inr hj))
  have hExact := runFrom_originalPreparedReportFamily M V beforeCCZ prior Pprep offset bank retained seed split tracks hActor
    lam C tape short count past hCount hHorizon (hPast.trans (by rw [hPrepClock])) hPrior ψ carried valid record
    (fun j hj => hCarry j (Or.inl hj)) hReady hDecoder hCommands hInput hMass sample
  have hWeight : bornWeight initial = bornWeight ψ :=
    (Equiv.sum_comp (xorMask_involutive carried).toPerm (fun z => ‖appendZeroState ψ (rounds*d) z‖^2)).trans
      (appendZeroState_bornWeight ψ (rounds*d))
  exact hExact.trans (congrArg (· * compiledTargetLaw lam C sample) hWeight)

end

end QSampVerif.HNTest.NativeMeasurement

end


