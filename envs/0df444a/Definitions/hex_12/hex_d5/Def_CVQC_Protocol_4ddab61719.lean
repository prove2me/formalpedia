-- Prove2me | Definitions.hex_12.hex_d5.Def_CVQC_Protocol_4ddab61719
-- name    : CVQC_Protocol_4ddab61719
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T04:10:28.717912+00:00
-- url     : https://prove2.me/theorems/12d5ae10-ded0-5ac1-bade-1808a7032439
-- title:
--   Honest Native Outputs
-- statement:
--   The native honest suffix law yields rejection and output total-variation bounds after averaging the private tape.
--
--   [Formal source for Honest Native Outputs.](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolHonestNativeOutputs.lean)
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolHonestNativeOutputs.lean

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

import Definitions.hex_82.hex_e2.Def_CVQC_ProtocolHonestPreparedEvent
import Definitions.hex_cc.hex_0e.Def_CVQC_Protocol_2800c19156

set_option Elab.async false

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolHonestNativeOutputs


set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript _root_.QSampVerif.NativeEvalProgram
open RSPMBQCSharedReplay IndependentEnsembleHybrid NativeRoundSerializer TriorthogonalCCZ RealCompilerLayout
open scoped Classical Matrix

attribute [local irreducible] protocolScale

noncomputable section

/-- The native honest continuation law for every original later tape
and every test on the accepted output alphabet. -/
def ProtocolHonestPreparedSuffixSpec {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (_hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    {sourceFn tagFn decode : Str → Str}
    (B : TM2ComputableInPolyTime (id : Str → Str) id sourceFn) [∀ k, Fintype (B.tm.Γ k)]
    (M : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (M.tm.Γ k)]
    (D : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (D.tm.Γ k)]
    (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit)
    (lam : ℕ) (C : TargetCircuit) : Prop :=
  ∀ (referenceTape : Str) (event : Finset Str),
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
      let embed (ψ : QState P.n) := appendZeroState (placeZeroSpectators placed ψ) work
      let ideal := ∑ s ∈ event, compiledTargetLaw lam C (some s)
      ProtocolCompactNativeBranchLaw S p front V x later key mask plans honest rounds event embed ideal

/-- Average the actual native honest law over the original private tape.
Every accepted event uses the same source error, which also bounds honest
rejection and total variation. -/
theorem protocolHonestPrepared_outputs
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCapEq : V.msgBound = front.msgBound)
    {sourceFn tagFn decode : Str → Str}
    (B : TM2ComputableInPolyTime (id : Str → Str) id sourceFn) [∀ k, Fintype (B.tm.Γ k)]
    (M : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (M.tm.Γ k)]
    (D : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (D.tm.Γ k)]
    (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit)
    (hCompiler : SourceCompilerCorrect S sourceFn) (hTag : RoutedTagCompilerCorrect tagFn)
    (hPrep : Pprep = protocolPreparationFrontProver B M family hCircuit)
    (hBase : ∀ lam C, physicalBase (commonInput lam C) =
      unary (routedComputationBase M.toTM2ComputableAux (protocolPreparationFrontSchedule B M family hCircuit lam C)))
    (hNative : ProtocolNativePreparedFinishSpec S b front V suffix offset physicalBase family Pprep D)
    (lam : ℕ) (C : TargetCircuit) (hCoin : V.coinLen = front.coinLen)
    (hNext : ∀ tape (tr : Transcript), let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hAccept : ∀ tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hClock : V.rounds (commonInput lam C) = front.rounds (commonInput lam C)+1+protocolThroughTargetRounds lam C)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε : ε < (1/512 : ℝ)) (hSmall : protocolPreparationError lam C ε ≤ 1)
    (hCorrect : S.CorrectWithin ((protocolScale lam C.encode.length)^b) protocolSourceDepth sourceCircuit.size ε)
    (hLaw : ProtocolHonestPreparedSuffixSpec (V := V) hFront B M D hCircuit lam C) :
    let prep := Pprep lam C
    let honest := appendSharedPipeline D.toTM2ComputableAux prep.appendDisclosure
      (sharedEvalBounds D prep.n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
      (protocolThroughTargetRounds lam C)
    outDist V honest lam C none ≤ protocolPreparationError lam C ε ∧
      tvDist (outDist V honest lam C) (compiledTargetCircuit lam C).pushSome ≤ protocolPreparationError lam C ε := by
  intro prep honest
  let x := commonInput lam C
  let μ := protocolScale lam C.encode.length
  let n := mbqcVertexCount (protocolPreparationGeometry lam C)
  let w := protocolPreparationPublicAttempts lam C*rspAttemptCoinWidth S (μ^b) protocolSourceDepth (protocolCoinPrecision μ)
  let extra := (4*n+n)+(protocolPreparationCoinWidths lam C).sum
  have hc : V.coinLen x = w+extra := (congrFun hCoin x).trans (protocolPreparation_coinSplit hFront lam C []).2
  apply honest_output_bounds_of_tape_events V honest lam C _ w extra hc
  intro event tail
  let referenceTape := List.replicate w false ++ List.ofFn tail
  let src := family lam C
  let plans := protocolRosterPlansFromTape lam C (offset x).length referenceTape
  let copies := dimensions plans
  let p := protocolPreparationFrontSetup src b lam C (suffix x).length plans
  let w' := rspAttemptCount p.calibration p.modes.length p.defect*rspAttemptCoinWidth S p.security p.depth p.bits
  have hW : w' = w := (protocolPreparation_coinSplit hFront lam C referenceTape).1
  have hDrop : referenceTape.drop w' = List.ofFn tail := by
    rw [← show (List.replicate w false).length = w' from List.length_replicate.trans hW.symm]
    exact List.drop_append_length
  have hGeo : copies = protocolPreparationGeometry lam C :=
    protocolRosterPlansFromTape_geometry lam C (offset x).length referenceTape
  have hColumns (ds : List MBQCDimensions) (h : ds = protocolPreparationGeometry lam C)
      (i : Fin ds.length) : 0 < ds[i].2 := by
    subst ds
    exact protocolPreparationGeometry_columns lam C _ (List.getElem_mem i.isLt)
  have hCols := hColumns copies hGeo
  have ⟨hSide,_⟩ := protocolPreparationPublicSetup_sameSizes src b lam C (suffix x).length plans hGeo
  have hM : mbqcPlanVertices plans ≤ p.side*p.side := by
    rw [← hSide,show mbqcPlanVertices plans = n from congrArg mbqcVertexCount hGeo]
    exact protocolPreparationPublic_fits lam C
  have hCap : 1 ≤ front.msgBound x := by
    have hCapEq' : front.msgBound x = p.messageCap := (hFront lam C referenceTape).2.2.2.2.2.2.2.2.1
    rw [hCapEq',protocolPreparationFrontSetup_cap src b lam C (suffix x).length plans hGeo]
    unfold rspHonestMessageCap
    omega
  have hBound := protocolHonestPreparedEvent_tape_lower hFront hCapEq B M D hCircuit hCompiler hTag hPrep hBase hNative
    lam C referenceTape event hNext hAccept hClock ε hε₀ hε hSmall hCorrect hM hCap hCols (hLaw referenceTape event hM)
  let lower := (∑ s ∈ event, compiledTargetLaw lam C (some s))-protocolPreparationError lam C ε
  let value (len : ℕ) (later : Str) :=
    rspFairAverage (fun seed : Qubits len => protocolTapeEvent V honest x (List.ofFn seed++later) event)
  have hAt : lower ≤ value w' (referenceTape.drop w') := hBound
  rw [hDrop] at hAt
  exact (congrArg (fun len => lower ≤ value len (List.ofFn tail)) hW).mp hAt

/-- A native honest suffix law on the original actor gives the uniform
exponential correctness bound required by the final compiler reduction. -/
theorem protocolHonestPrepared_outputs_eventually
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {Pprep P : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hFrontPPT : front.IsPPT) (hCap : V.msgBound = front.msgBound) (hCoin : V.coinLen = front.coinLen)
    {sourceFn tagFn decode : Str → Str}
    (B : TM2ComputableInPolyTime (id : Str → Str) id sourceFn) [∀ k, Fintype (B.tm.Γ k)]
    (M : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (M.tm.Γ k)]
    (D : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (D.tm.Γ k)]
    (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit)
    (hCompiler : SourceCompilerCorrect S sourceFn) (hTag : RoutedTagCompilerCorrect tagFn)
    (hPrep : Pprep = protocolPreparationFrontProver B M family hCircuit)
    (hBase : ∀ lam C, physicalBase (commonInput lam C) =
      unary (routedComputationBase M.toTM2ComputableAux (protocolPreparationFrontSchedule B M family hCircuit lam C)))
    (hNative : ProtocolNativePreparedFinishSpec S b front V suffix offset physicalBase family Pprep D)
    (hNext : ∀ lam C tape (tr : Transcript), let x := commonInput lam C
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
    (hLaw : ∀ lam C, C.Valid →
      ProtocolHonestPreparedSuffixSpec (V := V) hFront B M D hCircuit lam C) :
    ∃ lam₀ : ℕ, ∀ lam C, lam₀ ≤ lam → C.Valid →
      let ε := 4*Real.exp (-(protocolScale lam C.encode.length : ℝ))
      outDist V (P lam C) lam C none ≤ ε ∧
        tvDist (outDist V (P lam C) lam C) (compiledTargetCircuit lam C).pushSome ≤ ε := by
  obtain ⟨threshold,hSmall⟩ := protocolPreparationError_eventually_with_finish η hη hSecurity hFrontPPT hFront
  refine ⟨threshold,?_⟩
  intro lam C hLam hC err
  let μ := protocolScale lam C.encode.length
  obtain ⟨hCorrect,hε,hError,hCut⟩ := hSmall lam C hLam
  have hBound := protocolHonestPrepared_outputs hFront hCap B M D hCircuit hCompiler hTag hPrep hBase hNative
    lam C hCoin (hNext lam C) (hAccept lam C) (hClock lam C) (η μ) (hη μ) hε hCut hCorrect (hLaw lam C hC)
  rw [hActor]
  exact ⟨hBound.1.trans hError,hBound.2.trans hError⟩

end

end QSampVerif.HNTest.NativeMeasurement

end


