-- Prove2me | Definitions.hex_3c.hex_b9.Def_CVQC_Protocol_2c1bde537d
-- name    : CVQC_Protocol_2c1bde537d
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T04:25:25.098201+00:00
-- url     : https://prove2.me/theorems/3cb9a82e-32f5-5c3d-888a-9ccc123f19fb
-- title:
--   Honest Forest Output
-- statement:
--   - **Honest Forest Output.** The physical forest law evaluates each canonical copy branch through its exact original serialized preparation history.
--   - **Honest Original Outputs.** Quantitative honest correctness of the original full verifier and prover once the strict Section 10 continuation from each Four path is known.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolHonestForestOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolHonestForestOutput.lean), [Lem_QSampVerif_ProtocolHonestOriginalOutputs](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolHonestOriginalOutputs.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolHonestForestOutput.lean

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

import Definitions.hex_c8.hex_74.Def_CVQC_Protocol_62ac083a77
import Definitions.hex_12.hex_d5.Def_CVQC_Protocol_4ddab61719
import Definitions.hex_b5.hex_48.Def_CVQC_TargetCircuit_cd17c11093
import Definitions.hex_73.hex_61.Def_CVQC_Protocol_e5b9b94fd9
import Definitions.hex_cc.hex_15.Def_CVQC_CCZ_0743e9eead


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolHonestForestOutput


set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript QSampVerif.NativeEvalProgram TriorthogonalCCZ
open Distillation RealCompilerLayout RSPMBQCSharedReplay
open scoped Classical

attribute [local irreducible] protocolScale
attribute [local irreducible] Fintype.equivFin
attribute [local irreducible] NativeFixedTranscript.Path

noncomputable section

/-- The physical forest law evaluates each canonical copy branch through
its exact original serialized preparation history. -/
theorem protocolCompactNativeBranchLaw_of_forest
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCap : V.msgBound = front.msgBound) (lam : ℕ) (C : TargetCircuit) (referenceTape : Str)
    (base ambient : ℕ) (Q : Prover) (rounds : ℕ) (embed : QState ambient → QState Q.n)
    (hWeight : ∀ φ, bornWeight (embed φ) = bornWeight φ)
    (event : Finset Str) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let copies := dimensions plans
    let P := compactMBQCProver copies
    let m := mbqcPlanVertices plans
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let r := p.side
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let w := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let later := referenceTape.drop w
    let key := mbqcKeyTape referenceTape w m
    let mask := mbqcMaskTape referenceTape w m
    letI : NeZero r := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    ∀ (_hM : m ≤ r*r) (_hCap : 1 ≤ front.msgBound x) (_hCols : ∀ i : Fin copies.length, 0 < copies[i].2)
      (_hFit : base+m ≤ ambient) (place : Fin P.n ↪ Fin ambient)
      (_hPlace : ∀ i : Fin P.n, i.val < m → (place i).val = base+i.val),
      ProtocolHonestForestOutputLaw S p front V lam C boundary base later Q rounds embed →
      ProtocolCompactNativeBranchLaw S p front V x later key mask plans Q rounds event
        (fun φ => embed (placeZeroSpectators place φ)) (∑ s ∈ event, compiledTargetLaw lam C (some s)) := by
  intro x boundary plans copies P m p r N w later key mask hM hCapPos hCols hFit place hPlace hForest
  let _ : NeZero r := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
  unfold ProtocolCompactNativeBranchLaw
  intro _m _r axes hAxes labels raw a _log _keys branch _ _ _ tape history hHistory
  let φ : QState P.n := branch.2
  obtain ⟨R,hR⟩ := hForest tape history hHistory.2.2.1 hHistory.1 hHistory.2.1
  obtain ⟨ref,hState⟩ := protocolCanonical_originalForest hFront hCap lam C referenceTape tape history base ambient
    hM hCapPos hCols hFit place hPlace axes hAxes labels raw a hHistory R
  let ψ := placeZeroSpectators place φ
  let next (q : Transcript) := (V.next (V.view x tape q)).take (V.msgBound x)
  let output (q : Transcript) := V.output (V.view x tape q)
  have hExact (sample : Option Str) :
      runFrom (adaptiveParty next output) Q sample (front.rounds x+1) rounds history (embed ψ) =
        bornWeight (embed ψ) * compiledTargetLaw lam C sample := by
    have he : ψ = fourForestState R.originalWirePlacement R.originalColumns ref := hState
    rw [he]
    exact hR ref sample
  have hEvent := runFrom_compiledTargetEvent_of_law Q next output lam C (front.rounds x+1) rounds history (embed ψ) event hExact
  rw [hWeight,bornWeight_placeZeroSpectators] at hEvent
  exact hEvent.trans (mul_comm ..)

private theorem cvqcPrivate1_copyPhysicalCoordinates {ambient : ℕ} (m base work : ℕ)
    (fit : base+m ≤ work) (fits : work+m*7 ≤ ambient) (i : Fin (m+m*7)) (h : i.val < m) :
    (mbqcSplitPlacement m base work fit fits i).val = base+i.val := by
  rw [mbqcSplitPlacement_val,if_pos h]

/-- A full native forest law is sufficient for the compact honest suffix
specification on every actual later private tape. -/
theorem protocolHonestPreparedSuffixSpec_of_forest
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCap : V.msgBound = front.msgBound)
    {sourceFn tagFn decode : Str → Str}
    (B : TM2ComputableInPolyTime (id : Str → Str) id sourceFn) [∀ k, Fintype (B.tm.Γ k)]
    (M : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (M.tm.Γ k)]
    (D : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (D.tm.Γ k)]
    (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit)
    (hPrep : Pprep = protocolPreparationFrontProver B M family hCircuit)
    (hBase : ∀ lam C, physicalBase (commonInput lam C) =
      unary (routedComputationBase M.toTM2ComputableAux (protocolPreparationFrontSchedule B M family hCircuit lam C)))
    (lam : ℕ) (C : TargetCircuit)
    (hForest : ProtocolNativeHonestForestLaw (V := V) hFront physicalBase Pprep D lam C) :
    ProtocolHonestPreparedSuffixSpec (V := V) hFront B M D hCircuit lam C := by
  intro referenceTape event x src plans copies m P p N w later key mask A hK d hp hM hData prep placed
    gates reports rounds bounds honest work embed ideal
  let _ : NeZero p.side := ⟨hp.2.2.2.1.ne'⟩
  let pub := protocolPreparationPublicSetup lam C
  let pubN := protocolPreparationPublicAttempts lam C
  let publicCopies := protocolPreparationGeometry lam C
  let base := (physicalBase x).length
  let boundary := (offset x).length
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
  let Spec (R : Prover) :=
    let E := sharedEvalBounds D R.n gates reports
    let Q := appendSharedPipeline D.toTM2ComputableAux R.appendDisclosure E rfl rounds
    ProtocolHonestForestOutputLaw S p front V lam C boundary base later Q rounds
      (fun φ => appendZeroState φ (rounds*(E.width D.toTM2ComputableAux-E.data)))
  have hOriginal : Spec (Pprep lam C) := hForest referenceTape
  have hLaw : Spec prep := hEq ▸ hOriginal
  have hWidth : base+m ≤ prep.n := by
    rw [hBaseEq]
    exact (routedComputationBase_fits A d copies hData).trans (Nat.le_add_right _ _)
  have hPlace (i : Fin P.n) (hi : i.val < m) : (placed i).val = base+i.val :=
    (cvqcPrivate1_copyPhysicalCoordinates m (routedComputationBase A d) (d.tag.width A)
      (routedComputationBase_fits A d copies hData) le_rfl i hi).trans (congrArg (·+i.val) hBaseEq.symm)
  have hColumns (ds : List MBQCDimensions) (h : ds = protocolPreparationGeometry lam C)
      (i : Fin ds.length) : 0 < ds[i].2 := by
    subst ds
    exact protocolPreparationGeometry_columns lam C _ (List.getElem_mem i.isLt)
  have hPos : 1 ≤ front.msgBound x := by
    have hCapEq : front.msgBound x = p.messageCap := (hFront lam C referenceTape).2.2.2.2.2.2.2.2.1
    rw [hCapEq,protocolPreparationFrontSetup_cap src b lam C (suffix x).length plans hGeo]
    unfold rspHonestMessageCap
    omega
  exact protocolCompactNativeBranchLaw_of_forest hFront hCap lam C referenceTape base prep.n honest rounds
    (fun φ => appendZeroState φ work) (fun φ => appendZeroState_bornWeight φ work) event
    hM hPos (hColumns copies hGeo) hWidth placed hPlace hLaw

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolHonestOriginalOutputs


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open QSampVerif.NativeEvalProgram RealCompilerLayout

attribute [local irreducible] protocolScale Fintype.equivFin

/-- Quantitative honest correctness of the original full verifier and
prover once the strict Section 10 continuation from each Four path is known. -/
theorem protocolHonestOriginal_outputs_eventually
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {Pprep P : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hFour : ProtocolOriginalFourSuffix front beforeCCZ Pprep offset bank)
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hImpl : ProtocolHonestPreparationImplementation S family Pprep physicalBase)
    (hFrontPPT : front.IsPPT) (hCap : V.msgBound = front.msgBound) (hCoin : V.coinLen = front.coinLen)
    (hPriorCap : V.msgBound = prior.msgBound)
    (hPriorClock : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C)
    (hPriorNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    {decode : Str → Str} (D : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (D.tm.Γ k)]
    (hDecode : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      decode (evalProgram n g r E h) = rawEvalProgram n g r E h)
    (hNative : ProtocolNativePreparedFinishSpec S b front V suffix offset physicalBase family Pprep D)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hAccept : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hClock : ∀ lam C, V.rounds (commonInput lam C) = front.rounds (commonInput lam C)+1+protocolThroughTargetRounds lam C)
    (hActor : ∀ lam C, P lam C =
      appendSharedPipeline D.toTM2ComputableAux (Pprep lam C).appendDisclosure
        (sharedEvalBounds D (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
        (protocolThroughTargetRounds lam C))
    (η : ℕ → ℝ) (hη : ∀ μ, 0 ≤ η μ)
    (hSecurity : ∀ budget loss : ℝ, ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      (∀ L, S.CorrectWithin (μ^b) L (Real.exp (budget*(μ : ℝ)^2)) (η μ)) ∧
      Real.exp (loss*(μ : ℝ)^2) * η μ ≤ Real.exp (-(μ : ℝ)))
    (hTail : ∀ lam C, C.Valid →
      ProtocolOriginalCCZHonestTail (V := V) (beforeCCZ := beforeCCZ) hFront physicalBase Pprep D lam C) :
    ∃ lam₀ : ℕ, ∀ lam C, lam₀ ≤ lam → C.Valid →
      let ε := 4*Real.exp (-(protocolScale lam C.encode.length : ℝ))
      outDist V (P lam C) lam C none ≤ ε ∧
        tvDist (outDist V (P lam C) lam C) (compiledTargetCircuit lam C).pushSome ≤ ε := by
  obtain ⟨sourceFn,tagFn,B,T,sourceAlphabet,tagAlphabet,hCompiler,hTag,hCircuit,hPrep,hBase⟩ := hImpl
  let _ := sourceAlphabet
  let _ := tagAlphabet
  have hCapBefore := hPriorCap.trans hCCZ.2.2.2.2.2
  apply protocolHonestPrepared_outputs_eventually hFront hFrontPPT hCap hCoin B T D hCircuit hCompiler hTag hPrep hBase
    hNative hNext hAccept hClock hActor η hη hSecurity
  intro lam C hC
  have hOrder : beforeCCZ.rounds (commonInput lam C) ≤ prior.rounds (commonInput lam C) := by
    rw [hCCZ.2.2.2.1 lam C,hPriorClock lam C,protocolThroughCCZRounds]
    exact Nat.add_le_add_left (Nat.le_add_right _ _) _
  have hNextBefore (tape : Str) (tr : Transcript) (hLen : tr.length < beforeCCZ.rounds (commonInput lam C)) :
      let x := commonInput lam C
      V.next (V.view x tape tr) = beforeCCZ.next (beforeCCZ.view x tape tr) :=
    (hPriorNext lam C tape tr (hLen.trans_le hOrder)).trans (hCCZ.2.2.2.2.1 _ tape tr hLen)
  have hForest := protocolNativeHonestForestLaw_of_afterFour hFront hAuth hLayout hFour hCap hCapBefore
    D hDecode lam C hNextBefore (hTail lam C hC)
  exact protocolHonestPreparedSuffixSpec_of_forest hFront hCap B T D hCircuit hPrep hBase lam C hForest

end QSampVerif.HNTest.NativeMeasurement

end


