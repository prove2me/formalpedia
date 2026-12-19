-- Prove2me | Definitions.hex_c1.hex_d4.Def_CVQC_ProtocolPreparedFinishRuntime
-- name    : CVQC_ProtocolPreparedFinishRuntime
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T03:53:07.73007+00:00
-- url     : https://prove2.me/theorems/c1d4cea2-9c97-58fa-a7b0-25718a3e5451
-- title:
--   Prepared Finish Runtime
-- statement:
--   For fixed later coins, the compact finish effect represents the original output event across source coin prefixes and evaluates the placed native continuation.
--
--   [Formal source for Prepared Finish Runtime.](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparedFinishRuntime.lean)
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolPreparedFinishRuntime.lean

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

import Definitions.hex_ee.hex_67.Def_CVQC_StatePreparation_8de21c988a
import Definitions.hex_33.hex_e7.Def_CVQC_Protocol_813e6ead02

set_option Elab.async false

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolPreparedFinishRuntime


set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript _root_.QSampVerif.NativeEvalProgram
open RSPMBQCSharedReplay IndependentEnsembleHybrid NativeRoundSerializer TriorthogonalCCZ
open scoped Classical Matrix

attribute [local irreducible] protocolScale

noncomputable section

private theorem cvqcPrivate19_mbqcPrivateTape_of_drop (left right : Str) (w m : ℕ) (h : left.drop w = right.drop w) :
    mbqcKeyTape left w m = mbqcKeyTape right w m ∧ mbqcMaskTape left w m = mbqcMaskTape right w m := by
  have hAt (j : ℕ) : left.getD (w+j) false = right.getD (w+j) false := by
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_drop] using congrArg (fun str : Str => str.getD j false) h
  constructor
  · unfold mbqcKeyTape
    apply congrArg List.ofFn
    funext i
    exact hAt i.val
  · unfold mbqcMaskTape
    apply congrArg List.ofFn
    funext i
    simpa only [Nat.add_assoc] using hAt (4*m+i.val)

private theorem cvqcPrivate19_mbqcSplitPlacement_data_val {n : ℕ} (m base work : ℕ)
    (fit : base+m ≤ work) (hWork : work+m*7 ≤ n) (i : Fin m) :
    (mbqcSplitPlacement m base work fit hWork (Fin.castAdd (m*7) i)).val = base+i.val := by
  rw [mbqcSplitPlacement_val]
  exact if_pos i.isLt

private theorem cvqcPrivate19_originalCopyColumns (lam : ℕ) (C : TargetCircuit) (copies : List MBQCDimensions)
    (hGeo : copies = protocolPreparationGeometry lam C) (i : Fin copies.length) : 0 < copies[i].2 := by
  subst copies
  exact protocolPreparationGeometry_columns lam C _ (List.getElem_mem i.isLt)

/-- For fixed later coins, one bounded compact finish effect represents
the actual full original output event for every source coin prefix. It
also evaluates the actual original suffix on any placed compact input. -/
theorem protocolPreparedFinish_runtime
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCapEq : V.msgBound = front.msgBound)
    {sourceFn tagFn decode : Str → Str}
    (B : TM2ComputableInPolyTime (id : Str → Str) id sourceFn) [∀ k, Fintype (B.tm.Γ k)]
    (M : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (M.tm.Γ k)]
    (D : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (D.tm.Γ k)]
    (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit) (hTag : RoutedTagCompilerCorrect tagFn)
    (hPrep : Pprep = protocolPreparationFrontProver B M family hCircuit)
    (hBase : ∀ lam C, physicalBase (commonInput lam C) =
      unary (routedComputationBase M.toTM2ComputableAux (protocolPreparationFrontSchedule B M family hCircuit lam C)))
    (hNative : ProtocolNativePreparedFinishSpec S b front V suffix offset physicalBase family Pprep D)
    (lam : ℕ) (C : TargetCircuit) (referenceTape : Str) (event : Finset Str)
    (hNext : ∀ tape (tr : Transcript), let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hAccept : ∀ tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hClock : V.rounds (commonInput lam C) = front.rounds (commonInput lam C)+1+protocolThroughTargetRounds lam C) :
    let x := commonInput lam C
    let src := family lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length referenceTape
    let copies := dimensions plans
    let m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let p := protocolPreparationFrontSetup src b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let w := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let later := referenceTape.drop w
    let key := mbqcKeyTape referenceTape w m
    let mask := mbqcMaskTape referenceTape w m
    let A := M.toTM2ComputableAux
    let hK : 11 ≤ src.circuit.k := (congrArg COCircuit.k (hCircuit lam C)).ge
    let d := rspPublicRoutedSchedule B M src p.side N hK
    let hp := protocolPreparationFrontSetup_valid src b lam C (suffix x).length plans
    letI : NeZero p.side := ⟨hp.2.2.2.1.ne'⟩
    ∀ hM : m ≤ p.side*p.side,
      let hData := rspPublicRoutedSchedule_data_fit B M src p.side N hK copies hM
      let prep := routedSourceMBQCProver A d copies hData
      let placed := mbqcSplitPlacement m (routedComputationBase A d) (d.tag.width A)
        (routedComputationBase_fits A d copies hData) le_rfl
      let gates := protocolFourGateSlots lam C
      let reports := protocolFourReportSlots lam C
      let rounds := protocolThroughTargetRounds lam C
      let bounds := sharedEvalBounds D prep.n gates reports
      let honest := appendSharedPipeline D.toTM2ComputableAux prep.appendDisclosure bounds rfl rounds
      let work := rounds*(bounds.width D.toTM2ComputableAux-bounds.data)
      ∃ finish : (Fin (p.side*p.side) → Fin 9 → Axis) → (Fin (p.side*p.side) → Qubits 9) →
          Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ,
        (∀ axes labels rel, IndependentEnsembleHybrid.IsEffect (finish axes labels rel)) ∧
        (∀ axes labels rel tape hist,
          ProtocolPreparedFinishHistory S p front V x later (List.ofFn fun i => (axes i,labels i))
            (protocolFinishRaw (V.msgBound x) rel) (tape,hist) →
          ∀ ψ : QState P.n,
            runFrom (party (fun q => (V.next (V.view x tape q)).take (V.msgBound x))
              (fun q => acceptedEvent (V.output (V.view x tape q)) event)) honest (some [true])
              (front.rounds x+1) rounds hist (appendZeroState (placeZeroSpectators placed ψ) work) =
                (finish axes labels rel * Matrix.vecMulVec ψ (star ψ)).trace.re) ∧
        ∀ tape : Str, tape.drop w = later →
          (∑ s ∈ event, runParty (V.party x tape)
            (appendSharedPipeline D.toTM2ComputableAux (Pprep lam C).appendDisclosure
              (sharedEvalBounds D (Pprep lam C).n gates reports) rfl rounds) (V.rounds x) (some s)) =
            d.retainedTapeMass (S := S) (κ := p.security) (L := p.depth) (bits := p.bits)
              p.calibration p.defect p.modes hp.2.2.2.2.symm.le
              ((mbqcRetainedContinuation plans hM front x key mask).effectWithFinal
                (CanonicalMBQC.compactPlacement copies hM) finish) tape := by
  intro x src plans copies m P p N w later key mask A hK d hp hM hData prep placed gates reports rounds bounds honest work
  let _ : NeZero p.side := ⟨hp.2.2.2.1.ne'⟩
  let pub := protocolPreparationPublicSetup lam C
  let pubN := protocolPreparationPublicAttempts lam C
  let publicCopies := protocolPreparationGeometry lam C
  let base := (physicalBase x).length
  have hGeo : copies = publicCopies := protocolRosterPlansFromTape_geometry lam C (offset x).length referenceTape
  have ⟨hSide,hCount⟩ := protocolPreparationPublicSetup_sameSizes src b lam C (suffix x).length plans hGeo
  have hEq : Pprep lam C = prep := by
    rw [hPrep]
    exact routedProver_congr B M src src rfl pub.side p.side pubN N hSide hCount publicCopies copies hGeo.symm
      hK hK (protocolPreparationPublic_fits lam C) hM
  let origin (r N : ℕ) := routedComputationBase A (rspPublicRoutedSchedule B M src r N hK)
  have hBaseEq : base = routedComputationBase A d := by
    have hOrig : base = origin pub.side pubN := (congrArg List.length (hBase lam C)).trans List.length_replicate
    exact hOrig.trans (congrArg₂ origin hSide hCount)
  have hWidth : base+m ≤ prep.n := by
    rw [hBaseEq]
    exact (routedComputationBase_fits A d copies hData).trans (Nat.le_add_right _ _)
  let active := wireOffset base hWidth
  let data := Fin.castLEEmb (Nat.le_add_right m (m*7))
  have hPlace : data.trans placed = active := by
    apply Function.Embedding.ext
    intro j
    have hWire := cvqcPrivate19_mbqcSplitPlacement_data_val m (routedComputationBase A d) (d.tag.width A)
      (routedComputationBase_fits A d copies hData) le_rfl j
    exact Fin.ext (hWire.trans (congrArg (·+j.val) hBaseEq.symm))
  let ExactWitness (R : Prover) (fit : base+m ≤ R.n) :=
    let E := sharedEvalBounds D R.n gates reports
    let Q := appendSharedPipeline D.toTM2ComputableAux R.appendDisclosure E rfl rounds
    ProtocolPreparedFinishWitness S p front V x later Q (front.rounds x+1) rounds (r := p.side) (wireOffset base fit)
      (fun ψ => appendZeroState ψ (rounds*(E.width D.toTM2ComputableAux-E.data))) event (protocolFinishRaw (V.msgBound x))
  have hWitness : ∀ fit : base+m ≤ (Pprep lam C).n, ExactWitness (Pprep lam C) fit :=
    hNative lam C referenceTape p.side event (protocolFinishRaw (V.msgBound x))
  rw [hEq] at hWitness
  have hCompact : ProtocolPreparedFinishWitness S p front V x later honest (front.rounds x+1) rounds
      (r := p.side) active (fun ψ => appendZeroState ψ work) event (protocolFinishRaw (V.msgBound x)) := hWitness hWidth
  obtain ⟨finish,hBound,hLaw⟩ := hCompact.compact placed data hPlace
  refine ⟨finish,hBound,?_,?_⟩
  · intro axes labels rel tape hist hHistory ψ
    exact (hLaw axes labels rel tape hist hHistory).2 ψ
  intro tape hTape
  have hPrepare : front.rounds x = prep.steps.length := by
    have hPublic := protocolPreparationFrontProver_rounds B M family hCircuit b lam C (suffix x).length plans hGeo
    have hFront' := (hFront lam C referenceTape).2.2.2.2.2.2.1
    rw [← hPrep,hEq] at hPublic
    exact hFront'.trans hPublic.symm
  have hPlans : ∀ plan ∈ plans, plan.Valid := protocolRosterPlansFromTape_valid lam C (offset x).length referenceTape
  have hCols := cvqcPrivate19_originalCopyColumns lam C copies hGeo
  have hCode : p.evalCode = sourceCircuit.code := congrArg COCircuit.code (hCircuit lam C)
  have hPackets : SourcePacketsFit S p.security p.depth src.packetSize src.data src.gates src.reports := (hFront lam C referenceTape).2.1
  have hCap : front.msgBound x = p.messageCap := (hFront lam C referenceTape).2.2.2.2.2.2.2.2.1
  have hNativeCap : rspHonestMessageCap p.side N src.packetSize src.reports ≤ front.msgBound x := by
    rw [hCap,protocolPreparationFrontSetup_cap src b lam C (suffix x).length plans hGeo]
    exact Nat.le_add_right ..
  have hStart : 2*N+1+mbqcPlanEdgeRounds plans ≤ front.rounds x := by
    have h := (hFront lam C referenceTape).2.2.2.2.2.2.1
    change front.rounds x = 2*N+1+mbqcPlanEdgeRounds plans+_ at h
    omega
  have hSamePlans : protocolRosterPlansFromTape lam C (offset x).length tape = plans :=
    protocolRosterPlansFromTape_eq_of_drop lam C w (offset x).length tape referenceTape
      (hFront.sourceCoins_le_preparationOffset lam C referenceTape) hTape
  obtain ⟨hKey,hMask⟩ := cvqcPrivate19_mbqcPrivateTape_of_drop tape referenceTape w m hTape
  have hReplay (hist : Transcript) : frontReplay S setup front x tape p plans key mask (front.msgBound x) hist := by
    let Spec (ps : List MBQCCopyPlan) :=
      let p' := protocolPreparationFrontSetup src b lam C (suffix x).length ps
      letI : NeZero p'.side := ⟨(protocolPreparationFrontSetup_valid src b lam C (suffix x).length ps).2.2.2.1.ne'⟩
      let w' := rspAttemptCount p'.calibration p'.modes.length p'.defect*rspAttemptCoinWidth S p'.security p'.depth p'.bits
      frontReplay S setup front x tape p' ps (mbqcKeyTape tape w' (mbqcPlanVertices ps))
        (mbqcMaskTape tape w' (mbqcPlanVertices ps)) p'.messageCap hist
    have hActual : Spec (protocolRosterPlansFromTape lam C (offset x).length tape) :=
      (hFront lam C tape).2.2.2.2.2.2.2.2.2 hist
    have hPrivate : Spec plans := hSamePlans ▸ hActual
    change frontReplay S setup front x tape p plans (mbqcKeyTape tape w m) (mbqcMaskTape tape w m) p.messageCap hist at hPrivate
    rw [hKey,hMask,← hCap] at hPrivate
    exact hPrivate
  let next (hist : Transcript) := (V.next (V.view x tape hist)).take (V.msgBound x)
  let accept (hist : Transcript) := acceptedEvent (V.output (V.view x tape hist)) event
  have hReject (hist : Transcript) (hl : hist.length = front.rounds x)
      (hNo : front.output (front.view x tape hist) = none) (rest : Transcript) (_ : rest.length = rounds) :
      accept ((hist ++ [(next hist,[])]) ++ rest) = false := by
    let full := (hist ++ [(next hist,[])]) ++ rest
    have hTake : full.take (front.rounds x) = hist := by
      unfold full
      rw [List.append_assoc,← hl,List.take_append_length]
    cases he : V.output (V.view x tape full) with
    | none => change acceptedEvent (V.output (V.view x tape full)) event = false; rw [he]; rfl
    | some sample =>
      have hMust := hAccept tape full
      dsimp only at hMust
      have hPass : (V.output (V.view x tape full)).isSome = true := by rw [he]; rfl
      have h := hMust hPass
      rw [hTake,hNo] at h
      exact Bool.noConfusion (show false = true from h)
  have hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)) := rfl
  have hMassSetup := @rspPublicRoutedSchedule_completeOutputMass tagFn sourceFn B
    (inferInstance : ∀ k, Fintype (B.tm.Γ k)) M (inferInstance : ∀ k, Fintype (M.tm.Γ k))
    src hK hTag S setup front V x tape key mask p (inferInstance : NeZero p.side) plans
    hp hPlans hCode hModes hCols hPackets hNativeCap hM
  have hMassRun := @hMassSetup (fun hist => (hReplay hist).1) (fun hist => (hReplay hist).2.1)
    decode D (inferInstance : ∀ k, Fintype (D.tm.Γ k)) gates reports rounds event (congrFun hCapEq x) (hNext tape)
  have hMassFinish := hMassRun hPrepare (fun hist hl => (hReplay hist).2.2 (hStart.trans_eq hl.symm))
    hReject finish
  have hMass := hMassFinish
    (fun axes labels rel hist hHistory ψ =>
      (hLaw axes labels rel tape hist ((congrArg (fun suffixTape =>
        ProtocolPreparedFinishHistory S p front V x suffixTape (List.ofFn fun i => (axes i,labels i))
          (protocolFinishRaw (V.msgBound x) rel) (tape,hist)) hTape).mp hHistory)).1 ψ)
  rw [hEq,hClock]
  exact hMass

end

end QSampVerif.HNTest.NativeMeasurement

end


