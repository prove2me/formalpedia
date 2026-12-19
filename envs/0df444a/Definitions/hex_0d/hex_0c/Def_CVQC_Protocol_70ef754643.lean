-- Prove2me | Definitions.hex_0d.hex_0c.Def_CVQC_Protocol_70ef754643
-- name    : CVQC_Protocol_70ef754643
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:07:10.750002+00:00
-- url     : https://prove2.me/theorems/0d0cf67c-0bc6-56f9-a5fd-130214a260ef
-- title:
--   Prepared Target Report Family
-- statement:
--   - **Prepared Target Report Family.** The exact data, surviving original resources and verifier replay at the beginning of the target stage. The interpreter workspaces are handled separately from this core state.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolPreparedTargetReportFamily](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparedTargetReportFamily.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparedTargetReportFamily.lean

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

import Definitions.hex_bd.hex_6e.Def_CVQC_TargetCircuit_01288f33c6
import Definitions.hex_4c.hex_ac.Def_CVQC_Protocol_b36030d4de
import Definitions.hex_f9.hex_64.Def_CVQC_QuantumCircuits_20253a0c3d



set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 5200000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection Distillation _root_.QSampVerif.NativeEvalProgram
open scoped Classical
attribute [local irreducible] protocolScale

noncomputable section

/-- The exact data, surviving original resources and verifier replay at
the beginning of the target stage. The interpreter workspaces are
handled separately from this core state. -/
def OriginalTargetCoreInput (V beforeCCZ prior : ClassicalVerifier)
    (offset bank retained seed : Str → Str) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (base : Transcript) {ambient : ℕ} (φ : QState ambient) : Prop :=
  let x := commonInput lam C
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  ∃ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient) (state : NativeCCZKeyState v)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth)
    (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (resource : Fin (compiledTargetWord lam C).length → QState ambient)
    (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
    let orders (i : Fin (compiledTargetWord lam C).length) :=
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.val)
        (protocolDistillationOrderTable lam C (offset x).length tape)
    B.perm = flatTrapPermutation R.π ∧ B.roster = R.roster ∧ offset x = unary (offset x).length ∧
    (∀ tr, base <+: tr →
      let view := V.view x tape tr
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true ∧
      R.stateAt split tracks (beforeCCZ.rounds x) (V.msgBound x) tr = some state ∧
      retained view = encOpt (some state.verifierState.code) ∧
      bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
      seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place pads)) ∧
    (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (orders i) (resource i) (support i)) ∧
    TargetResourceWithin B.place support ∧
    (∀ i (x y : Qubits ambient), (∀ w ∈ support i, x w = y w) → resource i x = resource i y) ∧
    TargetInitializedJoint B.place resource support R.π pads φ

/-- A family of literal preparation reports reaching exact original
target inputs with full physical mass determines the complete output law.
Only accepted report arrays and their actual words are needed. -/
theorem runFrom_originalPreparedReportFamily {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (offset bank retained seed : Str → Str) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hActor : ProtocolTargetHonestContinuationSpec M V beforeCCZ prior Pprep offset bank retained seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (first count : ℕ) (past : Transcript) :
    let x := commonInput lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let rounds := protocolThroughTargetRounds lam C
    let start := protocolThroughCCZRounds lam C
    let P := (Pprep lam C).appendDisclosure
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds
    let work := rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let answer (tr : Transcript) := V.output (V.view x tape tr)
    first+count = start → start ≤ rounds → past.length = P.steps.length+first →
    prior.rounds x = P.steps.length+start →
    ∀ (ψ : QState P.n) (carried : Qubits Q.n)
      (valid : (Fin count → Qubits reports) → Prop)
      (record : (Fin count → Qubits reports) → Fin count → SharedEvalRecord P.n gates reports),
    let initial : QState Q.n := appendZeroState ψ work ∘ xorBits carried
    let successor (raw : Fin count → Qubits reports) := (List.ofFn (record raw)).foldl sharedEvalCoreStep ψ
    let words (raw : Fin count → Qubits reports) (tr : Transcript) :=
      ∀ j : Fin count, (tr[past.length+j.val]?).map Prod.snd = some (List.ofFn (raw j))
    (∀ j : Fin Q.n, j.val < P.n → carried j = false) →
    (∀ j : Fin rounds, first ≤ j.val →
      (sharedEvalPlacement M P gates reports rounds j).WorkspaceZero M.toTM2ComputableAux initial) →
    (∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n), decode (evalProgram n g r E h) = rawEvalProgram n g r E h) →
    (∀ raw, valid raw → ∀ tr, past <+: tr → tr.length = past.length+count → words raw tr → ∀ j : Fin count,
      (record raw j).reply = raw j ∧ next (tr.take (past.length+j.val)) =
        evalProgram P.n gates reports (record raw j).circuit (record raw j).dataFits) →
    (∀ raw, valid raw → ∀ tr, past <+: tr → tr.length = past.length+count → words raw tr →
      OriginalTargetCoreInput V beforeCCZ prior offset bank retained seed split tracks lam C tape tr (successor raw)) →
    (∑ raw, if valid raw then bornWeight (successor raw) else 0) = bornWeight ψ →
    ∀ sample : Option Str, runFrom (adaptiveParty next answer) Q sample
      (P.steps.length+first) (count+(targetReadRounds lam C).length) past initial =
      bornWeight initial * compiledTargetLaw lam C sample := by
  intro x gates reports rounds start P Q work next answer hCount hFits hPast hPrior ψ carried valid record initial
    successor words hCore hClean hDecode hCommands hInput hMass
  let good (tr : Transcript) (ξ : QState Q.n) : Prop :=
    tr.length = prior.rounds x ∧
    ∃ (φ : QState P.n) (mask : Qubits Q.n),
      (∀ j : Fin Q.n, j.val < P.n → mask j = false) ∧ ξ = appendZeroState φ work ∘ xorBits mask ∧
      OriginalTargetCoreInput V beforeCCZ prior offset bank retained seed split tracks lam C tape tr φ
  let fresh (_tr : Transcript) (ξ : QState Q.n) : Prop :=
    ∀ j : Fin rounds, start ≤ j.val →
      (sharedEvalPlacement M P gates reports rounds j).WorkspaceZero M.toTM2ComputableAux ξ
  let firstRound := P.steps.length+first
  let initialized (a : Path Q firstRound count) : Prop :=
    let leaf := adaptivePath Q next firstRound count a past initial
    good leaf.1 leaf.2 ∧ fresh leaf.1 leaf.2
  have hFit : first+count ≤ rounds := hCount ▸ hFits
  have hPrefixMass := sharedEvalAdaptivePath_full_mass M P gates reports rounds next first count hFit past ψ carried
    hCore good valid record hDecode (fun j => hClean _ (Nat.le_add_right first j.val)) hCommands
    (fun raw hv tr hp ht hw mask hm => by
      refine ⟨?_,successor raw,mask,hm,rfl,hInput raw hv tr hp ht hw⟩
      rw [ht,hPast,hPrior,add_assoc,hCount]) hMass
  have hFreshMass := sharedEval_good_mass_with_futureWork M P gates reports rounds next firstRound count past
    initial good (fun j hj => hClean j (by dsimp [firstRound] at hj; omega))
  have hFinish : firstRound+count = prior.rounds x := by
    dsimp [firstRound]
    rw [add_assoc,hCount,hPrior]
  have hFreshTime (j : Fin rounds) : firstRound+count ≤ P.steps.length+j.val ↔ start ≤ j.val := by
    rw [hFinish,hPrior,Nat.add_le_add_iff_left]
  have hInitialized : bornWeight initial ≤ ∑ a : Path Q firstRound count,
      @ite ℝ (initialized a) (Classical.propDecidable _)
        (bornWeight (adaptivePath Q next firstRound count a past initial).2) 0 := by
    refine hPrefixMass.trans (hFreshMass.trans ?_).le
    apply Finset.sum_congr rfl
    intro a _
    let leaf := adaptivePath Q next firstRound count a past initial
    have hIff : (good leaf.1 leaf.2 ∧ ∀ j : Fin rounds, firstRound+count ≤ P.steps.length+j.val →
        (sharedEvalPlacement M P gates reports rounds j).WorkspaceZero M.toTM2ComputableAux leaf.2) ↔ initialized a := by
      unfold initialized fresh
      simp only [hFreshTime]
      rfl
    by_cases ha : initialized a
    · rw [if_pos (hIff.mpr ha),if_pos ha]
    · rw [if_neg (fun h => ha (hIff.mp h)),if_neg ha]
  apply runFrom_compiledTargetLaw_of_initializedPrefixes Q next answer lam C firstRound count
    (targetReadRounds lam C).length past initial initialized _ hInitialized
  intro a ha leaf sample
  rcases ha with ⟨⟨hAt,φ,mask,hMask,hState,hTarget⟩,hReady⟩
  obtain ⟨B,R,state,hJobs,hDepth,pads,resource,support,hPerm,hRoster,hOffset,hView,hFrozen,hWithin,hSupport,hJoint⟩ := hTarget
  rw [hFinish,hState]
  exact hActor lam C tape leaf.1 hAt B R state hJobs hDepth pads resource support hPerm hRoster hOffset
    hView hFrozen hWithin hSupport φ mask hMask hJoint (hState ▸ hReady) sample

end

end QSampVerif.HNTest.NativeMeasurement


