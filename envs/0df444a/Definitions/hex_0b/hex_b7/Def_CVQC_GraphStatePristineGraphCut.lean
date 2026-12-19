-- Prove2me | Definitions.hex_0b.hex_b7.Def_CVQC_GraphStatePristineGraphCut
-- name    : CVQC_GraphStatePristineGraphCut
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T05:46:55.747243+00:00
-- url     : https://prove2.me/theorems/0bb7df2b-81b8-5765-86ea-e0479a363f2a
-- title:
--   Original graph cuts and spectator reference
-- statement:
--   Graph cuts after Bell reports, the guard on plans, and reference bounds for spectator workspace labels.
--
--   Formal source modules: [Lem_QSampVerif_ProtocolNativeOriginalGraphCut](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalGraphCut.lean), [Lem_QSampVerif_ProtocolNativeGraphObserverGuard](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphObserverGuard.lean), [Lem_QSampVerif_NativeMBQCOriginalSourceSpectatorReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalSourceSpectatorReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalGraphCut.lean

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

import Definitions.hex_91.hex_3f.Def_CVQC_StatePreparation_0332ab8b40
import Definitions.hex_ba.hex_83.Def_CVQC_GraphState_c74891f816


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalGraphCut


set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 13100

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay
open scoped Classical Matrix

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup

private theorem pristineGraphCut_appendBell_log {S : QFHEScheme} {p : RSPPublicSetup} [NeZero p.side]
    {cap : ℕ} {later : Str} {log : RSPAttemptLog} {tape : Str} {history : Transcript}
    (h : ProtocolSourceLogRealized S p cap later log (tape,history)) (message report : Str) :
    rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes (sourceFirstDecoder p.evalCode)
      tape ((history++[(message,report)]).map (fun row => row.2.take cap)) = log := by
  let raw := history.map (fun row => row.2.take cap)
  have hLen : raw.length = 2*rspAttemptCount p.calibration p.modes.length p.defect := by
    unfold raw
    rw [List.length_map]
    exact h.1
  have hAppend := (RSPMBQCSharedReplay.frontLog_appendBell S p tape raw (report.take cap) hLen).1
  simpa only [List.map_append,List.map_singleton,raw] using hAppend.trans h.2.2

private theorem pristineGraphCut_accepted_appendBell {S : QFHEScheme} {p : RSPPublicSetup}
    [NeZero p.side] {cap : ℕ} {later : Str} {log : RSPAttemptLog} {tape : Str} {history : Transcript}
    (h : ProtocolSourceLogRealized S p cap later log (tape,history)) (msg raw : Str) :
    rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes (sourceFirstDecoder p.evalCode)
      tape ((history++[(msg,raw)]).map (fun row => row.2.take cap)) =
      (rspAttemptChecks p.calibration p.defect p.modes.length log && rspTagReplyAccepted p.side log (raw.take cap)) := by
  let source := history.map (fun row => row.2.take cap)
  have hLen : source.length = 2*rspAttemptCount p.calibration p.modes.length p.defect := by
    rw [show source.length = history.length from List.length_map _]
    exact h.1
  have hLaw := rspVerifierAccepted_append_completedBell S p.security p.depth p.bits p.calibration p.defect p.side
    p.modes (sourceFirstDecoder p.evalCode) tape source (raw.take cap) hLen
  have hLog : rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
    (sourceFirstDecoder p.evalCode) tape source = log := h.2.2
  simp only [List.map_append,List.map_cons,List.map_nil]
  change rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes (sourceFirstDecoder p.evalCode)
    tape (source++[raw.take cap]) = _
  exact hLaw.trans (congrArg (fun v => rspAttemptChecks p.calibration p.defect p.modes.length v &&
    rspTagReplyAccepted p.side v (raw.take cap)) hLog)

/-- After the original Bell branch, the full preparation cut
is exactly the retained graph and terminal controller with its honest
source labels and private graph mask. The same prover raw path and
square physical Kraus product are used on arbitrary incoming density. -/
theorem protocolNativeOriginalGraphCut_of_bell
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape later : Str) (sourceHistory : Transcript)
    (log : RSPAttemptLog) (bellQuestion bellReply : Str) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let count := mbqcPlanEdgeRounds plans+(mbqcOriginalTerminalSizes plans).sum
    let before := sourceHistory++[(bellQuestion,bellReply)]
    let keys := rspMBQCKeyList log m (mbqcKeyTape tape bits m)
    let mask := mbqcMaskTape tape bits m
    let actual tr := (V.next (V.view x tape tr)).take (V.msgBound x)
    let retained := retainedNext plans keys mask front x
    let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,sourceHistory) →
    p.modes.length ≤ log.retained.length →
    let passes := rspAttemptChecks p.calibration p.defect p.modes.length log &&
      rspTagReplyAccepted p.side log (bellReply.take (V.msgBound x))
    front.rounds x = start+count ∧ ∀ a : Path P start count,
      let tail := adaptiveResourceHistory P retained start count a []
      adaptiveResourceHistory P actual start count a before = before++tail ∧
      adaptivePathKraus P actual start count a before = adaptivePathKraus P retained start count a [] ∧
      ((front.output (front.view x tape (before++tail))).isSome = true ↔ (passes && validateCopies plans 0 keys mask front x tail) = true) := by
  intro x plans p N start bits m count before keys mask actual retained inst hReal hKeep passes
  let _ : NeZero p.side := inst
  have hFrontTape := hFront lam C tape
  have hGeo : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C := protocolRosterPlansFromTape_geometry lam C _ tape
  have hCols (i : Fin (dimensions plans).length) : 0 < (dimensions plans)[i].2 := by
    change (plans.map MBQCCopyPlan.dimensions)[i].2 > 0
    have hm : (plans.map MBQCCopyPlan.dimensions)[i] ∈ protocolPreparationGeometry lam C := by
      rw [← hGeo]
      exact List.getElem_mem i.isLt
    exact protocolPreparationGeometry_columns lam C _ hm
  have hLen : before.length = start := by
    have he : sourceHistory.length = 2*N := hReal.1
    simp only [before,List.length_append,List.length_singleton,he,start]
  have hClk : front.rounds x = start+count := by
    have hc := hFrontTape.2.2.2.2.2.2.1
    change front.rounds x = start+mbqcPlanEdgeRounds plans+(List.map MBQCDimensions.terminalRounds (protocolPreparationGeometry lam C)).sum at hc
    rw [← hGeo,← mbqcVerifierCopies_terminalRounds 0 0 start plans,terminal_sizes plans start hCols] at hc
    change front.rounds x = start+mbqcPlanEdgeRounds plans+(mbqcOriginalTerminalSizes plans).sum at hc
    simpa only [count,Nat.add_assoc] using hc
  have hValid : p.Valid := hFrontTape.2.2.2.1
  have hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)) := by
    unfold p protocolPreparationFrontSetup
    rfl
  have hMsg : front.msgBound x = p.messageCap := hFrontTape.2.2.2.2.2.2.2.2.1
  have hCap3 : 3 ≤ front.msgBound x := by
    rw [hMsg]
    unfold p protocolPreparationFrontSetup rspSetupFromModes
    change 3 ≤ protocolPreparationFrontCap (family lam C) b lam C (suffix x).length
    unfold protocolPreparationFrontCap protocolFrontCap rspHonestMessageCap
    dsimp only
    omega
  have hLog := pristineGraphCut_appendBell_log hReal bellQuestion bellReply
  have hAccepted := pristineGraphCut_accepted_appendBell hReal bellQuestion bellReply
  have hRaw (r : Transcript) : r.map (fun row => row.2.take (front.msgBound x)) =
      r.map (fun row => row.2.take (V.msgBound x)) := by simp only [hCap]
  have hMessage (tail : Transcript) (hTail : tail.length < count) : actual (before++tail) = retained tail := by
    have ht : (before++tail).length < front.rounds x := by simp only [List.length_append,hLen,hClk]; omega
    have hSent := hNext lam C tape (before++tail) ht
    have hSpec := (hFrontTape.2.2.2.2.2.2.2.2.2 (before++tail)).2.1
    have hSetup := (hFrontTape.2.2.2.2.2.2.2.2.2 before).1
    have hLog' : log = rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
        (sourceFirstDecoder p.evalCode) tape (before.map fun row => row.2.take (front.msgBound x)) := by
      rw [hRaw before]
      exact hLog.symm
    have hh := frontNext_afterBell_clipped S setup front x tape (mbqcKeyTape tape bits m) mask p plans before tail log
      hCols hCap3 hSetup hValid (protocolRosterPlansFromTape_valid lam C _ tape) hModes hLog' hKeep hTail (hLen.symm ▸ hSpec)
    change (V.next (V.view x tape (before++tail))).take (V.msgBound x) = retained tail
    rw [hSent,hCap]
    exact hh
  refine ⟨hClk,fun a => ?_⟩
  intro tail
  obtain ⟨hHist,hK⟩ := adaptiveResourceHistoryKraus_prefixShift P actual retained before count hMessage start a
  refine ⟨hHist,hK,?_⟩
  have ht : tail.length = count := by simp only [tail,adaptiveResourceHistory_length,List.length_nil,Nat.zero_add]
  have hEnd : start+mbqcPlanEdgeRounds plans ≤ (before++tail).length := by
    rw [List.length_append,hLen,ht]
    unfold count
    omega
  have hOut := (hFrontTape.2.2.2.2.2.2.2.2.2 (before++tail)).2.2 hEnd
  have hTake : (before++tail).take start = before := by rw [← hLen,List.take_append_length]
  rw [hTake,← hMsg,hRaw before] at hOut
  let letters := before.map (fun row => row.2.take (V.msgBound x))
  let logNow := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
    (sourceFirstDecoder p.evalCode) tape letters
  let accepts := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
    (sourceFirstDecoder p.evalCode) tape letters
  change front.output (front.view x tape (before++tail)) =
    if accepts && validateCopies plans start (rspMBQCKeyList logNow m (mbqcKeyTape tape bits m)) mask front x (before++tail)
    then some [] else none at hOut
  have hPhysicalLog : logNow = log := hLog
  have hPhysicalGuard : accepts = passes := hAccepted
  rw [hPhysicalLog,hPhysicalGuard] at hOut
  rw [← hLen,validateCopies_append] at hOut
  rw [hOut]
  cases passes <;> cases validateCopies plans 0 keys mask front x tail <;> decide

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphObserverGuard


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay
open scoped Classical Matrix

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup

/-- At the common graph geometry, the original source and Bell guards
make the local strict copy predicate precisely the original preparation
front's acceptance decision on the same complete raw path. -/
theorem protocolNativeOriginalGraphGuard_onPlans
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape later : Str) (sourceHistory : Transcript)
    (log : RSPAttemptLog) (bell : Str × Str) (plans : List MBQCCopyPlan)
    (hPlans : plans = protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length tape) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let count := mbqcPlanEdgeRounds plans+(mbqcOriginalTerminalSizes plans).sum
    let before := sourceHistory++[bell]
    let keys := rspMBQCKeyList log m (mbqcKeyTape tape bits m)
    let mask := mbqcMaskTape tape bits m
    let retained := retainedNext plans keys mask front x
    let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,sourceHistory) →
    p.modes.length ≤ log.retained.length →
    rspAttemptChecks p.calibration p.defect p.modes.length log = true →
    rspTagReplyAccepted p.side log (bell.2.take (V.msgBound x)) = true →
    front.rounds x = start+count ∧ ∀ a : Path P start count,
      let tail := adaptiveResourceHistory P retained start count a []
      (front.output (front.view x tape (before++tail))).isSome = true ↔ validateCopies plans 0 keys mask front x tail = true := by
  subst plans
  rcases bell with ⟨q,raw⟩
  intro x p N start bits m count before keys mask retained inst hReal hKeep hScore hBell
  obtain ⟨hClock,hPath⟩ := protocolNativeOriginalGraphCut_of_bell hFront hCap hNext P lam C tape later
    sourceHistory log q raw hReal hKeep
  refine ⟨hClock,fun a => ?_⟩
  intro tail
  have h := (hPath a).2.2
  change (front.output (front.view x tape (before++tail))).isSome = true ↔
    ((rspAttemptChecks p.calibration p.defect p.modes.length log &&
      @rspTagReplyAccepted p.side inst log (raw.take (V.msgBound x))) && validateCopies _ 0 keys mask front x tail) = true at h
  rw [hScore,hBell,Bool.true_and,Bool.true_and] at h
  exact h

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceSpectatorReference


set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 12000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement Distillation
open MarkedSourcePrepass
open scoped Classical Matrix Kronecker ComplexOrder

private abbrev cvqcPrivate13_TagMemory (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)

/-- Complete the first replies of the unused original computation
sites while retaining all original source axes and tag labels. -/
noncomputable def nativeSourceGraphSpectatorLabelCompletion {r m : ℕ} [NeZero r] (hFit : m ≤ r*r)
    (label : RSPTagVertex r → Fin 9 → Axis × Bool) (word : Qubits (r*r-m)) (v : RSPTagVertex r) : Fin 9 → Axis × Bool :=
  let addr := nativeSourceGraphPrefixAddresses hFit
  let first := match addr.symm v with
    | .inl _ => label v 0
    | .inr j => ((label v 0).1,word j)
  Fin.cons first (fun j => label v j.succ)

theorem nativeSourceGraphSpectatorLabelCompletion_unused {r m : ℕ} [NeZero r] (hFit : m ≤ r*r)
    (label : RSPTagVertex r → Fin 9 → Axis × Bool) (word : Qubits (r*r-m)) (i : Fin (r*r-m)) :
    let v := nativeSourceGraphPrefixAddresses hFit (.inr i)
    nativeSourceGraphSpectatorLabelCompletion hFit label word v 0 = ((label v 0).1,word i) := by
  intro v
  unfold nativeSourceGraphSpectatorLabelCompletion
  rw [Fin.cons_zero]
  change (match (nativeSourceGraphPrefixAddresses hFit).symm ((nativeSourceGraphPrefixAddresses hFit) (.inr i)) with
    | .inl _ => label v 0
    | .inr j => ((label v 0).1,word j)) = _
  rw [Equiv.symm_apply_apply]

/-- At the original unused reply word the completed spectator is
exactly the one carried by the physical Bell and graph readout. -/
theorem nativeSourceGraphSpectatorLabelCompletion_original {r n m : ℕ} [NeZero r] (hFit : m ≤ r*r)
    (marks : Finset (RSPTagVertex r)) (s : RSPTagVertex r → Bool)
    (label : RSPTagVertex r → Fin 9 → Axis × Bool) (ψ₀ : QState n) :
    let word (j : Fin (r*r-m)) := (label (nativeSourceGraphPrefixAddresses hFit (.inr j)) 0).2
    nativeSourceGraphSpectatorKet hFit marks s (nativeSourceGraphSpectatorLabelCompletion hFit label word) ψ₀ =
      nativeSourceGraphSpectatorKet hFit marks s label ψ₀ := by
  intro word
  refine nativeSourceGraphSpectatorKet_congr hFit marks s _ _ ψ₀ (fun i => ?_) (fun _ _ => rfl)
  exact (nativeSourceGraphSpectatorLabelCompletion_unused hFit label word i).trans (Prod.eta _)

private theorem cvqcPrivate13_dummyTagOrientation (b : Bool) :
    orientedSourceTagState b (Z,false) = orientedSourceTagState false (Z,false) := by
  cases b
  · rfl
  · simp only [orientedSourceTagState,if_true,Bool.false_eq_true,if_false,sourceTagState_conj]
    have h : sourceTagConjugation (Z,false) = (Z,false) := by decide
    rw [h]

/-- The checked tag workspace is common to both graph majority
conventions. The changed flags at marked sites act only on real
dummy tag states. -/
theorem NativeSourceOrientationHistory.graphSpectatorWorkspace {S : QFHEScheme}
    {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type}
    (X : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) (b : Bool) :
    let s := if b then X.graphBankOrientation marks true else X.orientation marks
    X.input ⊗ₖ (orientationProduct (fun p : RSPTagVertex r × Fin 8 =>
      orientedSourceTagState (s p.1) (X.graphLabels marks a p.1 p.2.succ))) = X.computationReferenceAux marks a := by
  intro s
  have hTag (p : RSPTagVertex r × Fin 8) :
      orientedSourceTagState (s p.1) (X.graphLabels marks a p.1 p.2.succ) =
        orientedSourceTagState (X.orientation marks p.1) (X.labels marks a p.1 p.2.succ) := by
    change orientedSourceTagState (s p.1) (X.labels marks a p.1 p.2.succ) = _
    by_cases h : p.1 ∈ marks
    · simp only [NativeSourceOrientationHistory.labels,NativeSourceOrientationHistory.orientation,if_pos h]
      exact cvqcPrivate13_dummyTagOrientation _
    · cases b <;> simp only [s,Bool.false_eq_true,if_false,if_true,NativeSourceOrientationHistory.graphBankOrientation,if_neg h]
  unfold NativeSourceOrientationHistory.computationReferenceAux
  rw [show (fun p : RSPTagVertex r × Fin 8 => orientedSourceTagState (s p.1) (X.graphLabels marks a p.1 p.2.succ)) = _
    from funext hTag]

/-- The original checked source workspace is positive, with the
unchanged prover input and the actual pure checked tag states. -/
theorem NativeSourceOrientationHistory.graphSpectatorWorkspace_pos {S : QFHEScheme}
    {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type}
    (X : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (ψ₀ : QState n) (hInput : X.input = amplitudeDensity ψ₀) :
    (X.computationReferenceAux marks a).PosSemidef := by
  let η (p : RSPTagVertex r × Fin 8) := nativeOrientedLabelKet (X.orientation marks p.1) (X.labels marks a p.1 p.2.succ)
  let χ (p : cvqcPrivate13_TagMemory n r) := ψ₀ p.1 * ∏ j : RSPTagVertex r × Fin 8, η j (p.2 j)
  have h : X.computationReferenceAux marks a = amplitudeDensity χ := by
    unfold NativeSourceOrientationHistory.computationReferenceAux
    rw [hInput]
    simp only [← nativeOrientedLabelKet_density]
    ext x y
    simp only [Matrix.kroneckerMap_apply,orientationProduct,Matrix.of_apply,amplitudeDensity,Matrix.vecMulVec_apply,
      Pi.star_apply,χ,η,star_mul,star_prod,Finset.prod_mul_distrib]
    ring
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star χ

/-- The complete normalized unused reply average of the actual
source spectator has the original mixed computation and tag reference
in either majority sector. -/
theorem NativeSourceOrientationHistory.graphSpectatorReference_average {S : QFHEScheme}
    {κ L n r m : ℕ} [NeZero r] {I : Fin (r*r) → Type}
    (X : NativeSourceOrientationHistory S κ L n r I) (hFit : m ≤ r*r)
    (marks : Finset (RSPTagVertex r)) (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (b : Bool) (ψ₀ : QState n) (hNorm : bornWeight ψ₀ = 1) (hInput : X.input = amplitudeDensity ψ₀) :
    let W := Qubits (r*r-m)
    let s := if b then X.graphBankOrientation marks true else X.orientation marks
    let labels (w : W) := nativeSourceGraphSpectatorLabelCompletion hFit (X.graphLabels marks a) w
    (Fintype.card W : ℝ)⁻¹ • ∑ w : W, amplitudeDensity (nativeSourceGraphSpectatorKet hFit marks s (labels w) ψ₀) =
      liveReference W (X.computationReferenceAux marks a) := by
  intro W s labels
  let tag (p : RSPTagVertex r × Fin 8) := X.graphLabels marks a p.1 p.2.succ
  let axis (i : Fin (r*r-m)) := (X.graphLabels marks a (nativeSourceGraphPrefixAddresses hFit (.inr i)) 0).1
  have h := nativeSourceGraphSpectatorKet_average hFit marks s labels tag axis ψ₀ hNorm
    (fun _ _ _ => rfl) (nativeSourceGraphSpectatorLabelCompletion_unused hFit (X.graphLabels marks a))
  let Ω : Matrix (cvqcPrivate13_TagMemory n r) (cvqcPrivate13_TagMemory n r) ℂ :=
    amplitudeDensity ψ₀ ⊗ₖ (orientationProduct (fun p : RSPTagVertex r × Fin 8 => orientedSourceTagState (s p.1) (tag p)))
  change (Fintype.card W : ℂ)⁻¹ • ∑ w : W, amplitudeDensity (nativeSourceGraphSpectatorKet hFit marks s (labels w) ψ₀) =
    liveReference W Ω at h
  have hΩ : Ω = X.computationReferenceAux marks a := by
    unfold Ω
    rw [← hInput]
    exact X.graphSpectatorWorkspace marks a b
  rw [hΩ] at h
  ext i j
  have hEntry := congrArg (fun M : Matrix (W × cvqcPrivate13_TagMemory n r) (W × cvqcPrivate13_TagMemory n r) ℂ => M i j) h
  simpa only [Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,smul_eq_mul] using hEntry

/-- Fixing the unused marked first replies in the positive graph
reference adds their exact mass cost. Together with the active reply
condition there is one factor of two per original marked source site. -/
theorem nativeSourceGraphReference_markedUnused_le {r m : ℕ} [NeZero r]
    (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r))
    (mass : Qubits (r*r-m) → ℝ) (hMass : ∀ w, 0 ≤ mass w) (budget : ℝ)
    (hBudget : (Fintype.card (Qubits (r*r-m)) : ℝ)⁻¹ * ∑ w : Qubits (r*r-m), mass w ≤ budget) :
    let addr := nativeSourceGraphPrefixAddresses hFit
    let active := Finset.univ.filter (fun i : Fin m => addr (.inl i) ∈ marks)
    let unused := Finset.univ.filter (fun i : Fin (r*r-m) => addr (.inr i) ∈ marks)
    let A := {j : Fin (r*r-m) // j ∉ unused} → Bool
    ∀ (word : ↥unused → Bool),
    (2 : ℝ)^active.card * ((Fintype.card A : ℝ)⁻¹ * ∑ free : A,
      mass (nativeSourceComputationMarkedAnswers unused word free)) ≤ (2 : ℝ)^marks.card * budget := by
  intro addr active unused A word
  have hSplit := nativeSourceOriginalGraphMarkedReplies_card hFit marks
  change active.card + unused.card = marks.card at hSplit
  calc
    _ ≤ (2 : ℝ)^active.card * ((2 : ℝ)^unused.card * ((Fintype.card (Qubits (r*r-m)) : ℝ)⁻¹ *
        ∑ w : Qubits (r*r-m), mass w)) :=
      mul_le_mul_of_nonneg_left (nativeSourceComputation_markedAnswers_average_le unused word mass hMass) (by positivity)
    _ ≤ (2 : ℝ)^active.card * ((2 : ℝ)^unused.card * budget) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBudget (by positivity)) (by positivity)
    _ = _ := by rw [← mul_assoc,← pow_add,hSplit]

end QSampVerif.HNTest.NativeLabel

end


