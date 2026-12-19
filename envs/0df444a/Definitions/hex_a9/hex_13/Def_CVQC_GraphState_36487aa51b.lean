-- Prove2me | Definitions.hex_a9.hex_13.Def_CVQC_GraphState_36487aa51b
-- name    : CVQC_GraphState_36487aa51b
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T07:40:19.471482+00:00
-- url     : https://prove2.me/theorems/a9136a4e-6150-509c-ac7b-3c0a2c293791
-- title:
--   Original Ranked Graph Source Pair
-- statement:
--   - **Original Ranked Graph Source Pair.** Install both authenticated source arms on the same original ranked chart. At an active roster these are the literal guarded coefficients and the original selected observer.
--   - **Graph Four Recorded Family.** A literal recorded graph reader with no accepted seed is zero. When a seed passes, the same accepted continuation represents the entire original selected-pad fiber needed by the Four and CCZ folds.
--   - **Original Ranked Graph Clean Replay.** Use the packed clean-column lemma directly on the verifier's tape chart.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolOriginalRankedGraphSourcePair](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphSourcePair.lean), [Lem_QSampVerif_ProtocolNativeGraphFourRecordedFamily](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourRecordedFamily.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphCleanReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphCleanReplay.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphSourcePair.lean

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

import Definitions.hex_b1.hex_1c.Def_CVQC_GraphState_d9ad512927
import Definitions.hex_7c.hex_50.Def_CVQC_GraphState_68e969279a
import Definitions.hex_64.hex_c0.Def_CVQC_GraphState_3602eadd87


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphSourcePair


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 13000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel RSPMBQCSharedReplay
open Distillation CCZInjection MBQCPadWord
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate1_Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev cvqcPrivate1_Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ
private abbrev cvqcPrivate1_Ref (r m : ℕ) (S : Type*) := Qubits (r*r-m) × S
private abbrev cvqcPrivate1_Seed (p : List MBQCCopyPlan) := (Fin (mbqcPlanVertices p) → Key) × Qubits (mbqcPlanVertices p)
private abbrev cvqcPrivate1_Source (P : Prover) (r : ℕ) [NeZero r] (S : Type*) := Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × S) ℂ

/-- Install both authenticated source arms on the same original
ranked chart. At an active roster these are the literal guarded
coefficients and the original selected observer. The two incoming
ciphertext charges also agree on the full rank law. -/
theorem originalRankedGraphSourcePair_valid {A O S : Type*} [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S]
    {P : Prover} {front prior Vfy : ClassicalVerifier} {lam : ℕ} {C : TargetCircuit} {decode : Str → Option O}
    {r m stop cap : ℕ} [NeZero r] {p q : List MBQCCopyPlan}
    (master : MBQCOriginalRankedGraphRecord P p (cvqcPrivate1_Ref r m S) cap (stop+1))
    (geom : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : m = mbqcPlanVertices p) (hq : m = mbqcPlanVertices q) (fit : m ≤ r*r)
    (marks : Finset (Fin (r*r))) (equatorial : Fin (r*r) → Prop)
    (H : cvqcPrivate1_Den P) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4) (count bound : ℕ) (η : cvqcPrivate1_Ref r m S → ℂ)
    (KL KR : OriginalGraphSourceLabels p (hp ▸ fit) marks equatorial → cvqcPrivate1_Source P r S)
    (LL LR : OriginalGraphSourceLabels q (hq ▸ fit) marks equatorial → cvqcPrivate1_Source P r S)
    (ν ω : OriginalGraphSourceLabels p (hp ▸ fit) marks equatorial)
    (columns : ∀ i : Fin q.length, 0 < q[i].shape.columns) (selected : A ↪ cvqcPrivate1_Rows q)
    (active : Bool) (log : RSPAttemptLog) (witness : cvqcPrivate1_Seed q → Str × Transcript) (a : Outcome P.steps[stop]?)
    (read : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds q) →
       Path P (stop+1+mbqcPlanEdgeRounds q) (mbqcOriginalTerminalSizes q).sum →
       (A → ZMod 2 × ZMod 2) → cvqcPrivate1_Den P →ₗ[ℂ] (O → ℂ))
    (hObserve : active = true → protocolNativeGraphOriginalRecordedObserverSupported (Ref := cvqcPrivate1_Ref r m S)
      front prior Vfy P lam C stop r decode q columns witness log selected read) :
    let PKey := originalGraphSourceWord p (hp ▸ fit) marks equatorial
    let QKey (key : Fin (mbqcPlanVertices p) → Key) := originalGraphSourceWord q (hq ▸ fit) marks equatorial
      (key ∘ (finCongr (congrArg mbqcVertexCount geom)).symm)
    (active = true → ∀ key, KL (PKey key) = LL (QKey key) ∧ KR (PKey key) = LR (QKey key)) →
    ∃ (L' R' : OriginalGraphSourceLabels q (hq ▸ fit) marks equatorial → cvqcPrivate1_Source P r S)
      (EL ER : OriginalGraphSourceLabels p (hp ▸ fit) marks equatorial ≃ OriginalGraphSourceLabels q (hq ▸ fit) marks equatorial),
      (active = true → L' = LL ∧ R' = LR) ∧
      (∀ key, QKey key = EL (PKey key) ∧ QKey key = ER (PKey key)) ∧
      let src (plans : List MBQCCopyPlan) (h : m = mbqcPlanVertices plans) :=
        originalGraphSourceCommonSide plans h fit marks equatorial H conjugate pauli count bound η
      let u := src p hp KL ν
      let v := src p hp KR ω
      let l := src q hq L' (EL ν)
      let b := src q hq R' (ER ω)
      let obs (f : master.LiteralPhysicalPath) := let t := master.literalPhysicalPathEquiv geom f; read a t.1 t.2.2
      let cell : OriginalRankedGraphPairCell master A O q := ⟨geom,l,b,selected,columns,active,obs⟩
      (∀ f, ProtocolNativeSelectedGraphObserver front prior Vfy P lam C decode (cell.guardedObserver f)) ∧
      (∀ frame, (cell.arm false frame).Valid front prior Vfy lam C decode marks η u ∧
        (cell.arm true frame).Valid front prior Vfy lam C decode marks η v) ∧
      u.cipher = l.cipher.submatrix id (mbqcOriginalRosterGeometryBasis geom (cvqcPrivate1_Ref r m S) 0) ∧
      v.cipher = b.cipher.submatrix id (mbqcOriginalRosterGeometryBasis geom (cvqcPrivate1_Ref r m S) 0) ∧
      mbqcOriginalRosterGeometryCharacters geom 0 u.charge = l.charge ∧
      mbqcOriginalRosterGeometryCharacters geom 0 v.charge = b.charge := by
  intro PKey QKey hCoeff
  obtain ⟨L',hLeft,EL,hEL,hLC⟩ := originalGraphSourceCommonSide_extend geom hp hq fit marks equatorial H conjugate pauli
    count bound η KL LL (active = true) (fun h key => (hCoeff h key).1)
  obtain ⟨R',hRight,ER,hER,hRC⟩ := originalGraphSourceCommonSide_extend geom hp hq fit marks equatorial H conjugate pauli
    count bound η KR LR (active = true) (fun h key => (hCoeff h key).2)
  refine ⟨L',R',EL,ER,fun h => ⟨hLeft h,hRight h⟩,fun key => ⟨hEL key,hER key⟩,?_⟩
  intro src u v l b obs cell
  have hObs (f : master.LiteralPhysicalPath) (h : active = true) :
      ProtocolNativeSelectedGraphObserver front prior Vfy P lam C decode (obs f) := by
    let t := master.literalPhysicalPathEquiv geom f
    exact (hObserve h).toSelectedGraphObserver a t.1 t.2.2
  have hGuard (f : master.LiteralPhysicalPath) :
      ProtocolNativeSelectedGraphObserver front prior Vfy P lam C decode (cell.guardedObserver f) := by
    by_cases h : active = true
    · simpa only [cell,OriginalRankedGraphPairCell.guardedObserver,h,if_true] using hObs f h
    · intro pay
      exact Or.inl (by simp only [cell,OriginalRankedGraphPairCell.guardedObserver,if_neg h,Pi.zero_apply])
  have hOff (F : OriginalGraphSourceLabels q (hq ▸ fit) marks equatorial → cvqcPrivate1_Source P r S)
      (z : OriginalGraphSourceLabels q (hq ▸ fit) marks equatorial) (i : Fin q.length) (hi : i ∉ mbqcTouchedCopies q marks) :
      (src q hq F z).charge i = 0 :=
    originalGraphSourceCommonSide_charge_zero q hq fit marks equatorial H conjugate pauli count bound η F z i hi
  refine ⟨hGuard,?_,(hLC ν).1,(hRC ω).1,(hLC ν).2,(hRC ω).2⟩
  intro frame
  exact ⟨⟨hObs,fun _ => (hLC ν).1,fun _ => (hLC ν).2,rfl,hOff L' (EL ν)⟩,
    ⟨hObs,fun _ => (hRC ω).1,fun _ => (hRC ω).2,rfl,hOff R' (ER ω)⟩⟩

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphFourRecordedFamily


set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 11500
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open RSPMBQCSharedReplay MBQCPadWord TriorthogonalCCZ RealCompilerLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationFrontSetup
  protocolPreparationRunTapes FourRosterReplay.originalRosterTerminalByLeaf

private abbrev cvqcPrivate2_Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × Qubits (mbqcPlanVertices plans)

private abbrev cvqcPrivate2_Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)

private theorem cvqcPrivate2_originalGraphSeedAccepted
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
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
    let cap := V.msgBound x
    let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    ∀ (e : Path P start (mbqcPlanEdgeRounds plans))
      (t : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum) (s : cvqcPrivate2_Seed plans),
    let tail := originalGraphSeedHistory P plans front x start e t (List.ofFn s.1) (List.ofFn s.2)
    ProtocolSourceLogRealized S p cap later log (tape,sourceHistory) →
    p.modes.length ≤ log.retained.length →
    originalRSPGraphSeed plans log tape bits = s →
    (front.output (front.view x tape ((sourceHistory++[bell])++tail))).isSome = true →
    rspTagReplyAccepted p.side log (bell.2.take cap) = true ∧
      validateCopies plans 0 (List.ofFn s.1) (List.ofFn s.2) front x tail = true := by
  subst plans
  rcases bell with ⟨msg,raw⟩
  intro x p N start bits cap inst e t s tail hReal hKeep hSeed hSome
  let plans := protocolRosterPlansFromTape lam C (offset x).length tape
  let keys := rspMBQCKeyList log (mbqcPlanVertices plans) (mbqcKeyTape tape bits (mbqcPlanVertices plans))
  let mask := mbqcMaskTape tape bits (mbqcPlanVertices plans)
  have hKeys : List.ofFn s.1 = keys :=
    (congrArg (fun z : cvqcPrivate2_Seed plans => List.ofFn z.1) hSeed).symm.trans (originalRSPGraphSeed_keyList plans log tape bits)
  have hMask : List.ofFn s.2 = mask := (congrArg (fun z : cvqcPrivate2_Seed plans => List.ofFn z.2) hSeed).symm
  let physical := originalGraphSeedHistory P plans front x start e t keys mask
  have hTail : tail = physical := by
    change originalGraphSeedHistory P plans front x start e t (List.ofFn s.1) (List.ofFn s.2) = physical
    rw [hKeys,hMask]
  have hAccept := (protocolNativeOriginalGraphCut_of_bell hFront hCap hNext P lam C tape later sourceHistory log msg raw hReal hKeep).2
    (appendPath P start (mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum e t)
  have hPhysical : (front.output (front.view x tape ((sourceHistory++[(msg,raw)])++physical))).isSome = true := by
    rw [← hTail]
    exact hSome
  have h := hAccept.2.2.mp hPhysical
  change ((rspAttemptChecks p.calibration p.defect p.modes.length log && @rspTagReplyAccepted p.side inst log (raw.take cap)) &&
    validateCopies plans 0 keys mask front x physical) = true at h
  simp only [Bool.and_eq_true] at h
  have hBell := h.1.2
  have hValid := h.2
  refine ⟨hBell,?_⟩
  rw [hKeys,hMask,hTail]
  exact hValid

/-- A literal recorded graph reader with no accepted seed is zero.
When a seed passes, the same accepted continuation represents the
entire original selected-pad fiber needed by the Four and CCZ folds. -/
theorem protocolNativeOriginalGraph_fourPadFamily_onRecord
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank context : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCap : V.msgBound = beforeCCZ.msgBound) (hFrontCap : beforeCCZ.msgBound = front.msgBound)
    (hContext : ProtocolFourRosterContextSpec beforeCCZ offset bank context)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (reference : Str) (priorLog : RSPAttemptLog)
    {referenceKeys : List Str} :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let coinBits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let π := protocolPrivatePermutation lam C boundary reference
    let jobs := protocolPreparationJobs lam C
    let tapes := protocolPreparationRunTapes lam C boundary reference
    let plans := protocolRosterPlansFromTape lam C boundary reference
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let stop := 2*N
    let start := stop+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let cap := V.msgBound x
    let edge := mbqcPlanEdgeRounds plans
    let terminal := (mbqcOriginalTerminalSizes plans).sum
    let decode s := nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s)
    let Bell := Outcome P.steps[stop]?
    let Read := (cvqcPrivate2_Rows v d jobs → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
      (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)
    ∀ (R : FourRosterReplay v d coinBits (physicalBase x).length (Pprep lam C).n start
        (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes referenceKeys)
      (w : cvqcPrivate2_Seed plans → Str × Transcript) (log : cvqcPrivate2_Seed plans → RSPAttemptLog)
      (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
      (a : Bell) (e : Path P start edge) (t : Path P (start+edge) terminal)
      (observe : Bell → Path P start edge → Path P (start+edge) terminal → Read),
    (∀ s, ProtocolSourceLogRealized S p cap ((w s).1.drop bits) (log s) (w s) ∧
      (w s).1.drop boundary = reference.drop boundary ∧
      originalRSPGraphSeed plans (log s) (w s).1 bits = s ∧ p.modes.length ≤ (log s).retained.length ∧
      rspAttemptChecks p.calibration p.defect p.modes.length (log s) = true ∧
      ∀ raw, rspTagReplyAccepted p.side (log s) raw = rspTagReplyAccepted p.side priorLog raw) →
    protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref) front prior V P lam C stop p.side decode
      plans hCols w priorLog R.originalRosterTerminalByLeaf observe →
    protocolNativeGraphOriginalRecordedObserverRepresents (Ref := Ref) front prior V P lam C stop p.side decode
      plans hCols w priorLog R.originalRosterTerminalByLeaf observe →
    (∀ table, observe a e t table = 0) ∨
      ProtocolNativeOriginalGraphPadFamily S b front prior V Pprep suffix offset physicalBase family lam C P reference
        (observe a e t) := by
  intro x μ v d coinBits boundary π jobs tapes plans p inst N stop start bits cap edge terminal decode Bell Read
    R w log hCols a e t observe hSource hObserve hRepresents
  let _ : NeZero p.side := inst
  let bell := ((rspVerifierTagMessage p.side priorLog).take cap,reply P.steps[stop]? a)
  let tail (s : cvqcPrivate2_Seed plans) := originalGraphSeedHistory P plans front x start e t (List.ofFn s.1) (List.ofFn s.2)
  let pass (s : cvqcPrivate2_Seed plans) := validateCopies plans 0 (List.ofFn s.1) (List.ofFn s.2) front x (tail s) = true
  let bellPass := rspTagReplyAccepted p.side priorLog (bell.2.take cap) = true
  by_cases hAny : bellPass ∧ ∃ s, pass s
  · right
    have hEveryBell (s : cvqcPrivate2_Seed plans) : rspTagReplyAccepted p.side (log s) (bell.2.take cap) = true :=
      ((hSource s).2.2.2.2.2 _).trans hAny.1
    exact protocolNativeOriginalGraph_fourRepresentatives hFront hAuth hLayout hCap hFrontCap hContext hNext
      (Ref := Ref) P lam C reference bell R w (fun s => (w s).1.drop bits) log hCols e t
      (fun s => (hSource s).2.2.1) (fun s => (hSource s).2.1) (fun s => (hSource s).1)
      (fun s => (hSource s).2.2.2.1) (fun s => (hSource s).2.2.2.2.1)
      hEveryBell hAny.2 (observe a e t) (hRepresents a e t hAny.1)
  · left
    intro table
    rcases hObserve a e t table with hZero | ⟨s,hSome,_,_⟩
    · exact hZero
    let tape := (w s).1
    have hPlan : plans = protocolRosterPlansFromTape lam C boundary tape :=
      (protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary tape reference le_rfl (hSource s).2.1).symm
    have hAccepted := cvqcPrivate2_originalGraphSeedAccepted hFront (hCap.trans hFrontCap) hNext P lam C tape (tape.drop bits)
      (w s).2 (log s) bell plans hPlan e t s (hSource s).1 (hSource s).2.2.2.1 (hSource s).2.2.1 hSome
    have hBell : bellPass := ((hSource s).2.2.2.2.2 _).symm.trans hAccepted.1
    exact (hAny ⟨hBell,s,hAccepted.2⟩).elim

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphCleanReplay


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 13500
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open FourRosterReplay HonestSourceEval RealCompilerLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationFrontSetup preparationRosterPlans mbqcOriginalRosterCuts

private abbrev cvqcPrivate3_Copies (p : List MBQCCopyPlan) := Fin p.length
private abbrev cvqcPrivate3_Rows (p : List MBQCCopyPlan) := Σ i : cvqcPrivate3_Copies p, Fin p[i].shape.rows
private abbrev cvqcPrivate3_Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ
private abbrev cvqcPrivate3_Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev cvqcPrivate3_Selected (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev cvqcPrivate3_Columns (v d : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ
private abbrev cvqcPrivate3_Pad (v d : ℕ) (jobs : List PreparationTreeKind) := cvqcPrivate3_Selected v d jobs → ZMod 2 × ZMod 2
private abbrev cvqcPrivate3_Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) := preparationRosterPlans v d bits π jobs tapes
private abbrev cvqcPrivate3_Ref (r m : ℕ) (S : Type*) := Qubits (r*r-m) × S
private abbrev cvqcPrivate3_Src (P : Prover) (r : ℕ) [NeZero r] (S : Type*) :=
  Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × S) ℂ
private abbrev cvqcPrivate3_V (lam : ℕ) (C : TargetCircuit) := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
private abbrev cvqcPrivate3_D (lam : ℕ) (C : TargetCircuit) :=
  Nat.clog 2 ((protocolScale lam C.encode.length)^3+2*(8*protocolScale lam C.encode.length)+1)

def ProtocolOriginalRankedGraphCleanReplaySpec
    {Pprep : ℕ → TargetCircuit → Prover} {offset geometry physicalBase : Str → Str}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (family : ℕ → TargetCircuit → PublicSource) (b : ℕ) (suffix : Str → Str)
    (lam : ℕ) (C : TargetCircuit) (tape : Str)
    {P : Prover} {S : Type*} [Fintype S] [DecidableEq S] {p : List MBQCCopyPlan}
    {r m cap start : ℕ} [NeZero r] (_hv : 1 ≤ cvqcPrivate3_V lam C) : Prop :=
  let v := cvqcPrivate3_V lam C
  let d := cvqcPrivate3_D lam C
  let jobs := protocolPreparationJobs lam C
  let first := (offset (commonInput lam C)).length
  let π := protocolPrivatePermutation lam C first tape
  let plans := protocolRosterPlansFromTape lam C first tape
  let R := protocolNativeOriginalGraph_geometryRoster hLayout family b suffix lam C tape
  ∀ (geom : p.map MBQCCopyPlan.dimensions = (plans).map MBQCCopyPlan.dimensions)
    (hm : m = mbqcPlanVertices (plans)) (fit : m ≤ r*r)
    (marks : Finset (Fin (r*r))) (equatorial : Fin (r*r) → Prop)
    (H : cvqcPrivate3_Den P) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4) (count bound : ℕ) (η : cvqcPrivate3_Ref r m S → ℂ),
    let Letters := OriginalGraphSourceLabels plans (hm ▸ fit) marks equatorial
    ∀ (L K : Letters → cvqcPrivate3_Src P r S) (ν ω : Letters)
      (raw : MBQCOriginalRankedGraphRecord P plans (cvqcPrivate3_Ref r m S) cap start)
      (columns : ∀ i : cvqcPrivate3_Copies plans, 0 < plans[i].shape.columns) (leftFrame rightFrame : ℕ → Bool),
    let left := originalGraphSourceCommonSide plans hm fit marks equatorial H conjugate pauli count bound η L ν
    let right := originalGraphSourceCommonSide plans hm fit marks equatorial H conjugate pauli count bound η K ω
    let copies := mbqcOriginalRosterGeometryCopies geom
    let support := mbqcTouchedCopies p marks
    ∀ (phase : support → Fin 4) (dec : MBQCOriginalDecodedWords raw.width 0 raw.count)
      (hd : mbqcOriginalDecodedWordsPass raw.width raw.accepts 0 raw.count dec),
    let accepted := (mbqcOriginalStrictRecordEquiv raw.width raw.accepts 0 raw.count).symm ⟨dec,hd⟩
    raw.pairedClearPass columns left right leftFrame rightFrame η accepted →
    let u := copywisePolarizedVector support
      (fun i => raw.copyVector columns leftFrame left (copies i))
      (fun i => raw.copyVector columns rightFrame right (copies i)) phase
    ∀ (discarded : cvqcPrivate3_Drop R.originalRosterTerminalByLeaf → Bool) (a : PreparationRosterLeaf d jobs),
      a ∉ R.originalRosterGraphRecordBad marks raw.pauli →
      ∃ c : ℂ, (R.originalRosterGraphGatedSliceProduct raw copies u dec discarded).1 a.1 a.2 =
        c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π

/-- Use the packed clean-column lemma directly on the verifier's tape chart. -/
theorem protocolOriginalRankedGraphCleanReplay
    {Pprep : ℕ → TargetCircuit → Prover} {offset geometry physicalBase : Str → Str}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (family : ℕ → TargetCircuit → PublicSource) (b : ℕ) (suffix : Str → Str)
    (lam : ℕ) (C : TargetCircuit) (tape : Str)
    {P : Prover} {S : Type*} [Fintype S] [DecidableEq S] {p : List MBQCCopyPlan}
    {r m cap start : ℕ} [NeZero r] (hv : 1 ≤ cvqcPrivate3_V lam C) :
    ProtocolOriginalRankedGraphCleanReplaySpec hLayout family b suffix lam C tape
      (P := P) (S := S) (p := p) (r := r) (m := m) (cap := cap) (start := start) hv := by
  delta ProtocolOriginalRankedGraphCleanReplaySpec
  intro v d jobs first π plans R geom hm fit marks equatorial H conjugate pauli count bound η
    Letters L K ν ω raw columns leftFrame rightFrame left right copies support phase dec hd accepted hPass u discarded a hClean
  exact R.originalRosterGraphPackedGatedSlice_clean hv geom hm fit marks equatorial H conjugate pauli count bound η
    L K ν ω raw columns leftFrame rightFrame phase dec hd hPass discarded a hClean

end

end QSampVerif.HNTest.NativeMeasurement

end


