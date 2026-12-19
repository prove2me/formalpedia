-- Prove2me | Definitions.hex_36.hex_1a.Def_CVQC_GraphState_f4c7adbe14
-- name    : CVQC_GraphState_f4c7adbe14
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T10:25:11.350434+00:00
-- url     : https://prove2.me/theorems/361a4600-8caf-5c28-b364-fd65ac5ea3ff
-- title:
--   Original Ranked Graph Source Low Cell
-- statement:
--   - **Original Ranked Graph Source Low Cell.** The positive forest estimate uses one phase per supported copy and reads its outer product with the exact paired clear test and observer.
--   - **Graph Profile Square Chart.** Move the original marked mode profile to the physical source square by its chronological positions.
--   - **Graph Recorded Actor Transport.** The prover at the original physical Bell and graph clocks uses the conjugated strategy on the conjugated majority sector.
--   - **Pristine Mixed Reference Eventual.** The original mixed-reference budget holds eventually and uniformly for every actual ranked source tape of the original compiled verifier. The same threshold supplies both arms and all marked source families.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolOriginalRankedGraphSourceLowCell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphSourceLowCell.lean), [Lem_QSampVerif_ProtocolNativeGraphProfileSquareChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphProfileSquareChart.lean), [Lem_QSampVerif_ProtocolNativeGraphRecordedActorTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphRecordedActorTransport.lean), [Lem_QSampVerif_ProtocolNativePristineMixedReferenceEventual](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineMixedReferenceEventual.lean), [Lem_QSampVerif_ProtocolNativePristinePhysicalProfileCellAssembly](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristinePhysicalProfileCellAssembly.lean), [Lem_QSampVerif_ProtocolNativePristineRankedCanonicalRecorded](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineRankedCanonicalRecorded.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphHiddenSlices](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphHiddenSlices.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphPackedFrameMean](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphPackedFrameMean.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphSourceLowCell.lean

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

import Definitions.hex_64.hex_c0.Def_CVQC_GraphState_3602eadd87
import Definitions.hex_44.hex_0f.Def_CVQC_GraphState_e96e83f9b5
import Definitions.hex_d4.hex_da.Def_CVQC_GraphState_94d82c45bb
import Definitions.hex_7c.hex_50.Def_CVQC_GraphState_68e969279a
import Definitions.hex_62.hex_0e.Def_CVQC_GraphState_776d939768
import Definitions.hex_21.hex_39.Def_CVQC_GraphState_d7dbc0fe53
import Definitions.hex_34.hex_3a.Def_CVQC_GraphState_6142690a28
import Definitions.hex_5f.hex_62.Def_CVQC_Protocol_6b1b2e9dd7
import Definitions.hex_9c.hex_64.Def_CVQC_Protocol_7e414d61f9
import Definitions.hex_b9.hex_02.Def_CVQC_GraphState_210b05c854
import Definitions.hex_ba.hex_87.Def_CVQC_GraphState_e44a303775
import Definitions.hex_28.hex_44.Def_CVQC_GraphState_0b599fc7cd
import Definitions.hex_b1.hex_1c.Def_CVQC_GraphState_d9ad512927


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphSourceLowCell


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 13500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection NativeLabel
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate1_Ref (r m : ℕ) (S : Type*) := Qubits (r*r-m) × S
private abbrev cvqcPrivate1_Source (P : Prover) (r : ℕ) [NeZero r] (S : Type*) :=
  Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × S) ℂ
private abbrev cvqcPrivate1_Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows

/-- The positive forest estimate uses one phase per supported copy and
reads its outer product with the exact paired clear test and observer. -/
def originalRankedGraphPositiveForestBound {A O S R : Type*}
    [Fintype A] [Fintype O] [Fintype S] [DecidableEq S] [Fintype R]
    {P : Prover} {p : List MBQCCopyPlan} {cap start : ℕ}
    (master : MBQCOriginalRankedGraphRecord P p S cap start) (f : master.LiteralPhysicalPath)
    (plans : R → List MBQCCopyPlan) (cell : ∀ x, OriginalRankedGraphPairCell master A O (plans x))
    (leftFrame rightFrame : ℕ → Bool) (η : S → ℂ) (target : O → ℂ) (err : ℝ)
    (support : Finset (Fin p.length)) : Prop :=
  let raw := master.onPath f.1 f.2.1 f.2.2
  let record (x : R) := raw.transport (cell x).geometry
  let copies (x : R) := mbqcOriginalRosterGeometryCopies (cell x).geometry
  let cipher (x : R) := (Equiv.arrowCongr (mbqcOriginalRosterGeometryRows (cell x).geometry) (Equiv.refl Bool)).symm
  let a (x : R) (i : Fin p.length) := (record x).copyVector (cell x).columns leftFrame (cell x).left (copies x i)
  let b (x : R) (i : Fin p.length) := (record x).copyVector (cell x).columns rightFrame (cell x).right (copies x i)
  let keep (x : R) := (record x).pairedClearPass (cell x).columns (cell x).left (cell x).right leftFrame rightFrame η
  let read (x : R) := (record x).recordedTensorRead (copies x) (cell x).selected (cipher x) (keep x) ((cell x).guardedObserver f)
  ∀ phase : support → Fin 4, ∀ N : Matrix (Qubits P.n) (cvqcPrivate1_Rows p → Bool) ℂ,
    let z (x : R) := copywisePolarizedVector support (a x) (b x) phase
    acceptedL1 (centerAccepted target ((Fintype.card R : ℂ)⁻¹ • ∑ x : R, read x (copywiseOuterProduct (z x) (z x))
      (Matrix.vecMulVec (ciphertextCoefficients N) (star (ciphertextCoefficients N))))) ≤ 2*err*graphEffectiveCipherMass N

/-- At a literal low row, the signed estimate follows from the positive
forest estimate on the same recorded observer. Both physical arms use
the touched copies of the single packed source support. -/
theorem originalRankedGraphSourceLowCell_centered {A O S R : Type*}
    [Fintype A] [Fintype O] [Fintype S] [DecidableEq S] [Fintype R]
    {P : Prover} {p : List MBQCCopyPlan} {cap start r m : ℕ} [NeZero r]
    (master : MBQCOriginalRankedGraphRecord P p (cvqcPrivate1_Ref r m S) cap start) (f : master.LiteralPhysicalPath)
    (columns : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (plans : R → List MBQCCopyPlan) (cell : ∀ x, OriginalRankedGraphPairCell master A O (plans x))
    (hp : m = mbqcPlanVertices p) (hq : ∀ x, m = mbqcPlanVertices (plans x)) (fit : m ≤ r*r)
    (marks : Finset (Fin (r*r))) (equatorial : Fin (r*r) → Prop)
    (H : Matrix (Qubits P.n) (Qubits P.n) ℂ) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4)
    (count bound : ℕ) (η : cvqcPrivate1_Ref r m S → ℂ) (aux : Matrix (cvqcPrivate1_Ref r m S) (cvqcPrivate1_Ref r m S) ℂ)
    (L Rcoeff : ∀ x, OriginalGraphSourceLabels (plans x) (hq x ▸ fit) marks equatorial → cvqcPrivate1_Source P r S)
    (ν ω : ∀ x, OriginalGraphSourceLabels (plans x) (hq x ▸ fit) marks equatorial)
    (u v : MBQCOriginalRosterCoherentSide P.n p (cvqcPrivate1_Ref r m S) 0)
    (leftFrame rightFrame : ℕ → Bool)
    (d : ℕ) (hMarks : marks.card ≤ d) (target : O → ℂ) (err : ℝ) (hErr : 0 ≤ err)
    (hLeft : ∀ x, (cell x).left =
      originalGraphSourceCommonSide (plans x) (hq x) fit marks equatorial H conjugate pauli count bound η (L x) (ν x))
    (hRight : ∀ x, (cell x).right =
      originalGraphSourceCommonSide (plans x) (hq x) fit marks equatorial H conjugate pauli count bound η (Rcoeff x) (ω x))
    (hCipherL : ∀ x, u.cipher = (cell x).left.cipher.submatrix id (mbqcOriginalRosterGeometryBasis (cell x).geometry (cvqcPrivate1_Ref r m S) 0))
    (hCipherR : ∀ x, v.cipher = (cell x).right.cipher.submatrix id (mbqcOriginalRosterGeometryBasis (cell x).geometry (cvqcPrivate1_Ref r m S) 0))
    (hChargeL : ∀ x, mbqcOriginalRosterGeometryCharacters (cell x).geometry 0 u.charge = (cell x).left.charge)
    (hChargeR : ∀ x, mbqcOriginalRosterGeometryCharacters (cell x).geometry 0 v.charge = (cell x).right.charge) :
    let E := mbqcOriginalGraphMarkedEmbedding p (originalGraphSourceEquator p (hp ▸ fit) marks equatorial)
    let Frame := MBQCOriginalFourierChoice (fun j : Fin (mbqcPlanEdgeRounds p) =>
      decide (j.val ∈ mbqcOriginalMarkedFrameClocks E))
    let table (b : Frame) := MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds p)
      (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds p) b.val)
    ∀ leftChoice rightChoice : Frame, table leftChoice = leftFrame → table rightChoice = rightFrame →
    originalRankedGraphPositiveForestBound master f plans cell leftFrame rightFrame η target err (mbqcTouchedCopies p marks) →
    let raw := master.onPath f.1 f.2.1 f.2.2
    let Ω := amplitudeDensity (aux *ᵥ η)
    let ml := ({raw with frame := leftFrame} : MBQCOriginalRankedGraphRecord P p (cvqcPrivate1_Ref r m S) cap start).referenceMass columns u Ω
    let mr := ({raw with frame := rightFrame} : MBQCOriginalRankedGraphRecord P p (cvqcPrivate1_Ref r m S) cap start).referenceMass columns v Ω
    acceptedL1 (centerAccepted target ((Fintype.card R : ℂ)⁻¹ • ∑ x : R, (cell x).output leftFrame rightFrame aux f)) ≤
      4*16^d*err*Real.sqrt (ml*mr) := by
  intro E Frame table leftChoice rightChoice hTableL hTableR hPositive raw Ω ml mr
  let touched := mbqcTouchedCopies p marks
  have hTouched : touched.card ≤ d := (mbqcTouchedCopies_card_le p marks).trans hMarks
  have hClearL (x : R) :
      (cell x).left.clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput (plans x)) η := by
    rw [hLeft x]
    rfl
  have hClearR (x : R) :
      (cell x).right.clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput (plans x)) η := by
    rw [hRight x]
    rfl
  refine originalRankedGraphLowCell_centered master f columns plans cell u v leftFrame rightFrame η aux
    touched touched d hTouched hTouched target err hErr hCipherL hCipherR hChargeL hChargeR hClearL hClearR ?_ ?_
  · intro x i hi
    have hSupport (choice : Frame) :=
      originalGraphSourceFrameTable_support (cell x).geometry (hp ▸ fit) (hq x ▸ fit) marks equatorial choice
    have hAgreement := originalRankedGraphSourceCopyVectors_agree raw (cell x).geometry (hq x) fit
      marks equatorial H conjugate pauli count bound η (L x) (Rcoeff x) (ν x) (ω x) (cell x).columns leftFrame rightFrame
      (fun j hj hBit => hSupport leftChoice j hj ((congrFun hTableL j).trans hBit))
      (fun j hj hBit => hSupport rightChoice j hj ((congrFun hTableR j).trans hBit))
    simp only [Finset.union_self] at hi
    let record := raw.transport (cell x).geometry
    let copy := mbqcOriginalRosterGeometryCopies (cell x).geometry i
    change record.copyVector (cell x).columns leftFrame (cell x).left copy =
      record.copyVector (cell x).columns rightFrame (cell x).right copy
    rw [hLeft x,hRight x]
    exact hAgreement i hi
  · let positive := originalRankedGraphPositiveForestBound master f plans cell leftFrame rightFrame η target err
    change positive (touched ∪ touched)
    exact (congrArg positive (Finset.union_self touched)).mpr hPositive

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphProfileSquareChart


set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 12500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms MBQCPadWord
open scoped Classical

private abbrev cvqcPrivate2_Frame (p : List MBQCCopyPlan) {K : ℕ} (fit : mbqcPlanVertices p ≤ K)
    (T : Finset (Fin K)) (equatorial : Fin K → Prop) :=
  MBQCOriginalFourierChoice (fun j : Fin (mbqcPlanEdgeRounds p) => decide (j.val ∈ mbqcOriginalMarkedFrameClocks
    (mbqcOriginalGraphMarkedEmbedding p (originalGraphSourceEquator p fit T equatorial))))

/-- Move the original marked mode profile to the physical source
square by its chronological positions. -/
def originalGraphProfileOnSquare {K K' : ℕ} (h : K = K') (T : Finset (Fin K)) (profile : Fin T.card → Bool)
    (j : Fin K') : Prop :=
  originalGraphProfileEquatorial T profile ((finCongr h).symm j)

/-- The transported equatorial predicate is the actual source mode
at a marked square position of the original profile. -/
theorem originalGraphProfileOnSquare_mode {K K' : ℕ} (h : K = K') (T : Finset (Fin K)) (D : Finset (Fin K'))
    (hD : D = T.map (finCongr h).toEmbedding) (profile : Fin T.card → Bool) (modes : List RSPComputationMode)
    (hProfile : originalGraphMarkedModeProfile T modes = profile) (j : Fin K') (hj : j ∈ D) :
    originalGraphProfileOnSquare h T profile j ↔ modes.getD j.val .computational = .equatorial := by
  rw [hD,Finset.mem_map_equiv] at hj
  exact originalGraphProfileEquatorial_of_mem T modes profile hProfile ((finCongr h).symm j) hj

/-- Casting marked positions onto the physical source square keeps
both the exact Fourier frame tables and their long-key descriptions. -/
theorem originalGraphProfileChart_onSquare {K K' : ℕ} (h : K = K') (T : Finset (Fin K)) (D : Finset (Fin K'))
    (hD : D = T.map (finCongr h).toEmbedding) (profile : Fin T.card → Bool)
    (plans : List MBQCCopyPlan) (fit : mbqcPlanVertices plans ≤ K) :
    let profileMode := originalGraphProfileEquatorial T profile
    let whereAt := originalGraphProfileOnSquare h T profile
    let fit' := fit.trans h.le
    ∃ E : originalGraphProfileFrames plans fit T profile ≃ cvqcPrivate2_Frame plans fit' D whereAt,
      (∀ frame, MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds plans)
        (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds plans) frame.val) =
        MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds plans)
          (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds plans) (E frame).val)) ∧
      ∃ W : OriginalGraphSourceLabels plans fit T profileMode ≃ OriginalGraphSourceLabels plans fit' D whereAt,
        ∀ key, originalGraphSourceWord plans fit' D whereAt key = W (originalGraphSourceWord plans fit T profileMode key) := by
  subst K'
  have hIdentity : (finCongr (rfl : K = K)).toEmbedding = Function.Embedding.refl _ := by
    ext j
    rfl
  rw [hIdentity,Finset.map_refl] at hD
  subst D
  intro profileMode whereAt fit'
  exact ⟨Equiv.refl _,fun _ => rfl,Equiv.refl _,fun _ => rfl⟩

/-- The packed original marked square has precisely the physical
Fourier chart of its actual ranked mode profile. -/
theorem nativeSourcePristineGraphRawCell_originalMarkedProfileCharts {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup}
    [NeZero p.side] {N K m : ℕ} {hK : K = p.side*p.side} {hSize : m ≤ p.side*p.side}
    {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth} {reference : Question 9}
    {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (profile : Fin T.card → Bool) (plans : List MBQCCopyPlan) (fit : mbqcPlanVertices plans ≤ K) :
    let profileMode := originalGraphProfileEquatorial T profile
    let whereAt := originalGraphProfileOnSquare hK T profile
    let fit' := fit.trans hK.le
    ∃ E : originalGraphProfileFrames plans fit T profile ≃ cvqcPrivate2_Frame plans fit' cell.originalMarkedPositions whereAt,
      (∀ frame, MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds plans)
        (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds plans) frame.val) =
        MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds plans)
          (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds plans) (E frame).val)) ∧
      ∃ W : OriginalGraphSourceLabels plans fit T profileMode ≃ OriginalGraphSourceLabels plans fit' cell.originalMarkedPositions whereAt,
        ∀ key, originalGraphSourceWord plans fit' cell.originalMarkedPositions whereAt key = W (originalGraphSourceWord plans fit T profileMode key) := by
  have hD : cell.originalMarkedPositions = T.map (finCongr hK).toEmbedding :=
    nativeSourceCanonicalRawCell_markedPositions (rfl : K = K) T f hK
  exact originalGraphProfileChart_onSquare hK T cell.originalMarkedPositions hD profile plans fit

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedActorTransport


set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 10200

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate3_Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ
private abbrev cvqcPrivate3_Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev cvqcPrivate3_Inputs (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i
private abbrev cvqcPrivate3_Letters (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev cvqcPrivate3_Seed (p : List MBQCCopyPlan) := (Fin (mbqcPlanVertices p) → Key) × Qubits (mbqcPlanVertices p)

/-- The prover at the original physical Bell and graph clocks uses
the conjugated strategy on the conjugated majority sector. -/
abbrev nativeRecordedGraphProver (P : Prover) (majority : Bool) : Prover :=
  ⟨P.n,if majority then P.conjugated.steps else P.steps⟩

/-- The exact dependent original Bell, edge and terminal replies
of a recorded graph observer. -/
abbrev NativeRecordedGraphObserver (P : Prover) (N : ℕ) (majority : Bool) (plans : List MBQCCopyPlan) (A O : Type*) :=
  let prover := nativeRecordedGraphProver P majority
  let stop := 2*N
  Outcome prover.steps[stop]? → Path prover (stop+1) (mbqcPlanEdgeRounds plans) →
    Path prover (stop+1+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum →
      (A → ZMod 2 × ZMod 2) → cvqcPrivate3_Den P →ₗ[ℂ] (O → ℂ)

/-- Only the literal clock and majority indices change when the
canonical observer is moved to the shared packed source chart. -/
def nativeRecordedGraphObserverEquiv (P : Prover) (plans : List MBQCCopyPlan) (A O : Type*)
    {N N' : ℕ} {majority majority' : Bool} (hN : N = N') (hMajority : majority = majority') :
    NativeRecordedGraphObserver P N majority plans A O ≃ NativeRecordedGraphObserver P N' majority' plans A O :=
  Equiv.cast (congrArg₂ (fun n b => NativeRecordedGraphObserver P n b plans A O) hN hMajority)

/-- Moving the actual observer to the common clock preserves its
original selected rows, accepted replies and entire source witness
tape. -/
theorem protocolNativeGraphOriginalRecordedObserverSupported_transport {A O Ref : Type*}
    [Fintype O] [DecidableEq O] [Fintype Ref] [DecidableEq Ref]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    {N N' : ℕ} {majority majority' : Bool} (hN : N = N') (hMajority : majority = majority')
    (r : ℕ) [NeZero r] (decode : Str → Option O) (plans : List MBQCCopyPlan)
    (columns : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (witness : cvqcPrivate3_Seed plans → Str × Transcript) (log : RSPAttemptLog) (selected : A ↪ cvqcPrivate3_Rows plans)
    (observe : NativeRecordedGraphObserver P N majority plans A O) :
    protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref) front prior V (nativeRecordedGraphProver P majority)
      lam C (2*N) r decode plans columns witness log selected observe ↔
    protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref) front prior V (nativeRecordedGraphProver P majority')
      lam C (2*N') r decode plans columns witness log selected
        (nativeRecordedGraphObserverEquiv P plans A O hN hMajority observe) := by
  cases hN
  cases hMajority
  rfl

/-- The original literal recorded graph output reads the same
physical observer after exact clock and majority transport. -/
theorem protocolNativeGraphOriginalRecordedOutput_transport {A O R B I J : Type*}
    [Fintype A] [Fintype R] [DecidableEq R] [Fintype I] [Fintype J] {e₁ z₁ e₂ z₂ : ℕ}
    (front : ClassicalVerifier) (P : Prover) (x : Str)
    {N N' : ℕ} {majority majority' : Bool} (hN : N = N') (hMajority : majority = majority')
    (cap r : ℕ) [NeZero r] (plans : List MBQCCopyPlan) (columns : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (log : RSPAttemptLog) (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ)
    (spectator : Matrix R J ℂ) (aux : Matrix R R ℂ)
    (equator₁ : Fin e₁ ↪ cvqcPrivate3_Inputs plans) (comp₁ : Fin z₁ ↪ cvqcPrivate3_Inputs plans)
    (equator₂ : Fin e₂ ↪ cvqcPrivate3_Inputs plans) (comp₂ : Fin z₂ ↪ cvqcPrivate3_Inputs plans)
    (K : cvqcPrivate3_Letters e₁ z₁ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ)
    (L : cvqcPrivate3_Letters e₂ z₂ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ)
    (selected : A ↪ cvqcPrivate3_Rows plans) (allowL : cvqcPrivate3_Letters e₁ z₁ → Prop) (allowR : cvqcPrivate3_Letters e₂ z₂ → Prop)
    (observe : NativeRecordedGraphObserver P N majority plans A O) :
    protocolNativeGraphOriginalRecordedOutput front (nativeRecordedGraphProver P majority) x (2*N) cap r plans columns
      log E ψ φ spectator aux equator₁ comp₁ equator₂ comp₂ K L selected allowL allowR observe =
    protocolNativeGraphOriginalRecordedOutput front (nativeRecordedGraphProver P majority') x (2*N') cap r plans columns
      log E ψ φ spectator aux equator₁ comp₁ equator₂ comp₂ K L selected allowL allowR
        (nativeRecordedGraphObserverEquiv P plans A O hN hMajority observe) := by
  cases hN
  cases hMajority
  rfl

/-- The original authenticated source witness keeps its exact tape
and transcript when the attempt count is read on the shared chart.
Its source span and seed read use the same transported boundary. -/
theorem nativeRecordedGraphSourceWitness_transport {S : QFHEScheme}
    (p : RSPPublicSetup) [NeZero p.side] (lam : ℕ) (C : TargetCircuit) (cap boundary : ℕ) (after : Str)
    (plans : List MBQCCopyPlan) {N N' : ℕ} (hN : N = N')
    (log : cvqcPrivate3_Seed plans → RSPAttemptLog) (witness : cvqcPrivate3_Seed plans → Str × Transcript) (priorLog : RSPAttemptLog) :
    let witnessAt (count : ℕ) :=
      let bits := count*rspAttemptCoinWidth S p.security p.depth p.bits
      ∀ seed : cvqcPrivate3_Seed plans, ProtocolSourceLogRealized S p cap ((witness seed).1.drop bits) (log seed) (witness seed) ∧
        (witness seed).1.drop boundary = after ∧
        protocolRosterPlansFromTape lam C boundary (witness seed).1 = plans ∧
        originalRSPGraphSeed plans (log seed) (witness seed).1 bits = seed ∧
        p.modes.length ≤ (log seed).retained.length ∧
        rspAttemptChecks p.calibration p.defect p.modes.length (log seed) = true ∧
        rspVerifierTagMessage p.side (log seed) = rspVerifierTagMessage p.side priorLog ∧
        ∀ raw, rspTagReplyAccepted p.side (log seed) raw = rspTagReplyAccepted p.side priorLog raw
    witnessAt N ↔ witnessAt N' := by
  cases hN
  rfl

/-- Reindex the original raw source Kraus record inside the same
literal graph observer, keeping all other original sums fixed. -/
theorem protocolNativeGraphOriginalRecordedOutput_reindexRaw {A O R B I I' J : Type*}
    [Fintype A] [Fintype R] [DecidableEq R] [Fintype I] [Fintype I'] [Fintype J] {e₁ z₁ e₂ z₂ : ℕ}
    (front : ClassicalVerifier) (P : Prover) (x : Str) (stop cap r : ℕ) [NeZero r]
    (plans : List MBQCCopyPlan) (columns : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (log : RSPAttemptLog) (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ)
    (spectator : Matrix R J ℂ) (aux : Matrix R R ℂ)
    (equator₁ : Fin e₁ ↪ cvqcPrivate3_Inputs plans) (comp₁ : Fin z₁ ↪ cvqcPrivate3_Inputs plans)
    (equator₂ : Fin e₂ ↪ cvqcPrivate3_Inputs plans) (comp₂ : Fin z₂ ↪ cvqcPrivate3_Inputs plans)
    (K : cvqcPrivate3_Letters e₁ z₁ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ)
    (L : cvqcPrivate3_Letters e₂ z₂ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ)
    (selected : A ↪ cvqcPrivate3_Rows plans) (allowL : cvqcPrivate3_Letters e₁ z₁ → Prop) (allowR : cvqcPrivate3_Letters e₂ z₂ → Prop)
    (observe : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds plans) →
      Path P (stop+1+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum →
        (A → ZMod 2 × ZMod 2) → cvqcPrivate3_Den P →ₗ[ℂ] (O → ℂ)) (index : I' ≃ I) :
    protocolNativeGraphOriginalRecordedOutput front P x stop cap r plans columns log E ψ φ spectator aux
      equator₁ comp₁ equator₂ comp₂ K L selected allowL allowR observe =
    protocolNativeGraphOriginalRecordedOutput front P x stop cap r plans columns log E ψ φ spectator aux
      equator₁ comp₁ equator₂ comp₂ (fun d i => K d (index i)) (fun d i => L d (index i)) selected allowL allowR observe := by
  unfold protocolNativeGraphOriginalRecordedOutput
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : rspTagReplyAccepted r log ((reply P.steps[stop]? a).take cap) = true
  · simp only [if_pos h]
    rw [← index.sum_comp]
  · simp only [if_neg h]

/-- The recorded observer and both source operators can be read on the
common clock, shared prior log and shared raw source index in one step. -/
theorem protocolNativeGraphOriginalRecordedOutput_onCommonCell {A O R B I I' J : Type*}
    [Fintype A] [Fintype R] [DecidableEq R] [Fintype I] [Fintype I'] [Fintype J]
    {e₁ z₁ e₂ z₂ : ℕ}
    (front : ClassicalVerifier) (P : Prover) (x : Str)
    {N N' : ℕ} {majority majority' : Bool} (hN : N = N') (hMajority : majority = majority')
    (cap r : ℕ) [NeZero r] (plans : List MBQCCopyPlan) (columns : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (oldLog log : RSPAttemptLog) (hLog : oldLog = log)
    (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ)
    (spectator : Matrix R J ℂ) (aux : Matrix R R ℂ)
    (equator₁ : Fin e₁ ↪ cvqcPrivate3_Inputs plans) (comp₁ : Fin z₁ ↪ cvqcPrivate3_Inputs plans)
    (equator₂ : Fin e₂ ↪ cvqcPrivate3_Inputs plans) (comp₂ : Fin z₂ ↪ cvqcPrivate3_Inputs plans)
    (K : cvqcPrivate3_Letters e₁ z₁ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ)
    (L : cvqcPrivate3_Letters e₂ z₂ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ)
    (selected : A ↪ cvqcPrivate3_Rows plans) (allowL : cvqcPrivate3_Letters e₁ z₁ → Prop) (allowR : cvqcPrivate3_Letters e₂ z₂ → Prop)
    (observe : NativeRecordedGraphObserver P N majority plans A O) (index : I' ≃ I) :
    protocolNativeGraphOriginalRecordedOutput front (nativeRecordedGraphProver P majority) x (2*N) cap r plans columns
      oldLog E ψ φ spectator aux equator₁ comp₁ equator₂ comp₂ K L selected allowL allowR observe =
    protocolNativeGraphOriginalRecordedOutput front (nativeRecordedGraphProver P majority') x (2*N') cap r plans columns
      log E ψ φ spectator aux equator₁ comp₁ equator₂ comp₂
      (fun d i => K d (index i)) (fun d i => L d (index i)) selected allowL allowR
      (nativeRecordedGraphObserverEquiv P plans A O hN hMajority observe) := by
  subst log
  refine (protocolNativeGraphOriginalRecordedOutput_transport front P x hN hMajority cap r plans columns
    oldLog E ψ φ spectator aux equator₁ comp₁ equator₂ comp₂ K L selected allowL allowR observe).trans ?_
  exact protocolNativeGraphOriginalRecordedOutput_reindexRaw front (nativeRecordedGraphProver P majority') x
    (2*N') cap r plans columns oldLog E ψ φ spectator aux equator₁ comp₁ equator₂ comp₂ K L selected allowL allowR
    (nativeRecordedGraphObserverEquiv P plans A O hN hMajority observe) index

/-- The outer mean over original unused replies keeps its full
denominator under the exact original finite reindexing. -/
theorem nativeRecordedGraphUnusedMean_reindex {U U' Y : Type*} [Fintype U] [Fintype U']
    [AddCommMonoid Y] [Module ℂ Y] (index : U' ≃ U) (read : U → Y) :
    (Fintype.card U : ℂ)⁻¹ • ∑ u : U, read u =
      (Fintype.card U' : ℂ)⁻¹ • ∑ u : U', read (index u) := by
  rw [Fintype.card_congr index,index.sum_comp]

/-- The shared raw cell and the original mode book index exactly the
same unused replies at their original chronological positions. -/
def nativeSourcePristineGraphRawCell_originalBook_unusedEquiv {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) :
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    cell.OriginalGraphUnused ≃ actual.OriginalGraphUnused := by
  intro actual
  subst N'
  subst m'
  cases hModes
  exact Equiv.refl _

/-- Reindexing the unused reply and shared spectator coordinates
preserves the exact original coherent spectator column. -/
theorem nativeSourcePristineGraphRawCell_originalBook_spectator_apply {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f)
    (majority : Bool) (u : cell.OriginalGraphUnused) :
    let Ref (k : ℕ) := Qubits (p.side*p.side-k) × (Qubits P.n × (RSPTagVertex p.side × Fin 8 → Bool))
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    let index := nativeSourcePristineGraphRawCell_originalBook_unusedEquiv P p hN hm hK hSize modes hModes cipher reference T f cell
    let carry := Equiv.cast (congrArg Ref hm)
    ∀ v : Ref m, actual.originalGraphSpectator modes rfl majority (index u) (carry v) =
      cell.originalGraphSpectator modes hModes majority u v := by
  intro Ref actual index carry v
  subst N'
  subst m'
  cases hModes
  rfl

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineMixedReferenceEventual


set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14600
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeLabel.MarkedSourcePrepass
open scoped Classical

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput protocolScale

/-- The original mixed-reference budget holds eventually and uniformly
for every actual ranked source tape of the original compiled verifier.
The same threshold supplies both arms and all marked source families. -/
theorem protocolNativePristineMixedReferenceMass_eventually
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hS : S.Efficient) (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hFrontPPT : front.IsPPT) (hCap : V.msgBound = front.msgBound)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ) (hSecurity : QFHEPowerSecurity S b η) (q : Polynomial ℕ) :
    ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam → ∀ P : Prover, P.size ≤ q.eval (lam+C.encode.length) →
      let x := commonInput lam C
      front.rounds x ≤ V.rounds x →
      ∀ tape : Str,
      let plans := protocolRosterPlansFromTape lam C (offset x).length tape
      let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
      let valid : p.Valid := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
      let _ : NeZero p.side := ⟨valid.2.2.2.1.ne'⟩
      let N := rspAttemptCount p.calibration p.modes.length p.defect
      ∀ (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits)
        (T : Finset (Fin p.modes.length)) (f : ↥T → SourceDefectFamily), T.card < p.defect →
      ∀ right, nativeSourceCanonicalPristineMixedReferenceMass (S := S) P p N valid.2.2.2.2 setupCoins
        (fun _ => default) reference (fun _ => 0) T f right ∈ Set.Icc 0 1 := by
  have hReference := reference.fixedCode_length _ (reference.code_fits_of_jointSize hRef)
  obtain ⟨bellThreshold,hBell⟩ := protocolNativePristineLowWindow_eventually
    hS hη hSecurity hFrontPPT hFront hProj hSuffix hPrior hCap hNext reference hReference q
  obtain ⟨correctThreshold,hCorrect⟩ := protocolPreparationError_eventually_with_finish (V := front)
    η (fun μ => (hη μ).le)
    (fun budget loss => by
      obtain ⟨threshold,hSecure⟩ := hSecurity budget loss
      exact ⟨threshold,fun μ hμ => (hSecure μ hμ).2⟩) hFrontPPT hFront
  refine ⟨max bellThreshold correctThreshold,?_⟩
  intro lam C hLam P hP x hTime tape plans p valid inst N setupCoins T f hT arm
  let _ : NeZero p.side := inst
  let μ := protocolScale lam C.encode.length
  have hTimeCorrect := hCorrect lam C ((le_max_right _ _).trans hLam)
  obtain ⟨advice⟩ := protocolNativeSourcePreparedAdvice hFront hCap lam C (η μ) hTimeCorrect.2.1 hTimeCorrect.1
  have hSecurityDepth : (p.security,p.depth) = (μ^b,protocolSourceDepth) := by
    unfold p protocolPreparationFrontSetup rspSetupFromModes
    rfl
  have hWidth : p.security = μ^b := congrArg Prod.fst hSecurityDepth
  have hDepth : p.depth = protocolSourceDepth := congrArg Prod.snd hSecurityDepth
  let originalAdvice : RSPPreparedSourceAdvice S p.security p.depth (V.msgBound x) := by
    rw [hWidth,hDepth]
    exact advice
  let code : Str → Option Unit := fun _ => none
  let weight : Unit → ℝ := fun _ => 0
  have hBound := hBell lam C tape ((le_max_left _ _).trans hLam) P hP p rfl originalAdvice code weight
    (fun _ => ⟨le_rfl,zero_le_one⟩) hTime
  rw [nativeSourceCanonicalPristineMixedReferenceMass_eq]
  exact hBound.2.2 setupCoins T f hT arm

private theorem cvqcPrivate4_mixedReference_onModeCount {S : QFHEScheme} (P : Prover) (p : RSPPublicSetup) [NeZero p.side]
    (K : ℕ) (hModes : p.modes.length = K) (hK : K = p.side*p.side) (reference : Question 9)
    (base : ∀ (setup : Fin (rspAttemptCount p.calibration p.modes.length p.defect) → NativeSourceSetupWithoutTags p.bits)
      (T : Finset (Fin p.modes.length)) (f : ↥T → SourceDefectFamily), T.card < p.defect →
      ∀ arm, nativeSourceCanonicalPristineMixedReferenceMass (S := S) P p
        (rspAttemptCount p.calibration p.modes.length p.defect) (hModes.trans hK) setup
        (fun _ => default) reference (fun _ => 0) T f arm ∈ Set.Icc 0 1) :
    let N := rspAttemptCount p.calibration K p.defect
    ∀ (setup : Fin N → NativeSourceSetupWithoutTags p.bits) (T : Finset (Fin K))
      (f : ↥T → SourceDefectFamily), T.card < p.defect → ∀ arm,
    let moved := nativeSourceCastFamily hModes.symm T f
    nativeSourceCanonicalPristineMixedReferenceMass (S := S) P p N (hModes.trans hK) setup
      (fun _ => default) reference (fun _ => 0) moved.1 moved.2 arm ≤ 1 := by
  subst K
  intro N setup T f hT arm moved
  exact (base setup T f hT arm).2

/-- Every profile of the actual original ranked average uses the same
unit normalization for the two physical source references. -/
theorem protocolNativePristineRankedProfileReference_eventually
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hS : S.Efficient) (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hFrontPPT : front.IsPPT) (hCap : V.msgBound = front.msgBound)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ) (hSecurity : QFHEPowerSecurity S b η) (q : Polynomial ℕ) :
    ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam → ∀ P : Prover, P.size ≤ q.eval (lam+C.encode.length) →
    let x := commonInput lam C
    let d := 8*protocolScale lam C.encode.length
    let pub := protocolPreparationPublicSetup lam C
    let K := pub.side*pub.side
    front.rounds x ≤ V.rounds x →
    ∀ (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily), T.card < d → ∀ i : Fin T.card → Bool,
    let tape := protocolNativePristineRankedProfileTape (family lam C) b lam C (suffix x).length (offset x).length T i
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let valid := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
    let _ : NeZero p.side := ⟨valid.2.2.2.1.ne'⟩
    let fit := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans
      (protocolRosterPlansFromTape_geometry lam C (offset x).length tape)).1
    let hK : K = p.side*p.side := congrArg (fun n : ℕ => n*n) fit
    let hModes : p.modes.length = K := valid.2.2.2.2.trans hK.symm
    let N := rspAttemptCount p.calibration K p.defect
    ∀ arm (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits),
    let marked := nativeSourceCastFamily hModes.symm T f
    nativeSourceCanonicalPristineMixedReferenceMass (S := S) P p N (hModes.trans hK)
      setupCoins (fun _ => default) reference (fun _ => 0) marked.1 marked.2 arm ≤ 1 := by
  obtain ⟨threshold,hNorm⟩ := protocolNativePristineMixedReferenceMass_eventually hS hFront hProj hSuffix hFrontPPT hCap
    hPrior hNext reference hRef hη hSecurity q
  refine ⟨threshold,?_⟩
  intro lam C hLam P hP x d pub K hTime T f hT i tape plans p valid inst fit hK hModes N arm setupCoins marked
  let _ : NeZero p.side := inst
  have hDefect : p.defect = d := by
    unfold p protocolPreparationFrontSetup rspSetupFromModes
    rfl
  have hT' : T.card < p.defect := hDefect.symm ▸ hT
  have hAt := hNorm lam C hLam P hP hTime tape
  exact cvqcPrivate4_mixedReference_onModeCount P p K hModes hK reference hAt setupCoins T f hT' arm

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristinePhysicalProfileCellAssembly


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 15200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical

attribute [local irreducible] protocolPreparationPublicSetup protocolPreparationGeometry protocolScale
  protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput TargetCircuit.encode

private abbrev cvqcPrivate5_Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)

private abbrev cvqcPrivate5_K (lam : ℕ) (C : TargetCircuit) :=
  (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
private abbrev cvqcPrivate5_M (lam : ℕ) (C : TargetCircuit) := mbqcVertexCount (protocolPreparationGeometry lam C)
private abbrev cvqcPrivate5_cutoff (lam : ℕ) (C : TargetCircuit) := 256*(8*protocolScale lam C.encode.length)
private abbrev cvqcPrivate5_Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)

/-- The original frame pairs and their two positive reference budgets
at one admitted packed cell of a marked mode profile. -/
structure OriginalPristineProfileCellBounds {O F L : Type*} [Fintype O] [Fintype F] [Fintype L]
    (literal : Bool → O → ℂ) (target : O → ℝ) (error refL refR : ℝ) where
  output : Bool → F × L → F × L → O → ℂ
  left : Bool → F × L → ℝ
  right : Bool → F × L → ℝ
  readout : ∀ neg, literal neg = ∑ a : F × L, ∑ c : F × L, output neg a c
  left_av : ∀ frame, (∑ ν : L, ∑ neg : Bool, left neg (frame,ν)) ≤ refL
  right_av : ∀ frame, (∑ ν : L, ∑ neg : Bool, right neg (frame,ν)) ≤ refR
  left_nonneg : ∀ neg a, 0 ≤ left neg a
  right_nonneg : ∀ neg c, 0 ≤ right neg c
  cross : ∀ neg a c, acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (output neg a c)) ≤
    error * Real.sqrt (left neg a * right neg c)

/-- The physical estimate is needed at the sign read by the original
record. Both the literal reader and its reference allocation vanish
at the other sign. -/
def OriginalPristineProfileCellBounds.of_sign {O F L : Type*} [Fintype O] [Fintype F] [Fintype L]
    (literal : Bool → O → ℂ) (target : O → ℝ) (error refL refR : ℝ) (sign : Bool)
    (out : F × L → F × L → O → ℂ) (left right : F × L → ℝ)
    (hSelected : literal sign = ∑ a : F × L, ∑ c : F × L, out a c)
    (hSkipped : ∀ neg, neg ≠ sign → literal neg = 0)
    (hLeft : ∀ frame, (∑ ν : L, left (frame,ν)) ≤ refL)
    (hRight : ∀ frame, (∑ ν : L, right (frame,ν)) ≤ refR)
    (hPosL : ∀ a, 0 ≤ left a) (hPosR : ∀ c, 0 ≤ right c)
    (hCross : ∀ a c, acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (out a c)) ≤
      error * Real.sqrt (left a * right c)) :
    OriginalPristineProfileCellBounds (F := F) (L := L) literal target error refL refR where
  output neg a c := if neg = sign then out a c else 0
  left neg a := if neg = sign then left a else 0
  right neg c := if neg = sign then right c else 0
  readout neg := by
    by_cases h : neg = sign
    · simpa only [h,if_true] using hSelected
    · simp only [if_neg h,Finset.sum_const_zero,hSkipped neg h]
  left_av frame := by simpa using hLeft frame
  right_av frame := by simpa using hRight frame
  left_nonneg neg a := by split <;> simp only [hPosL,le_refl]
  right_nonneg neg c := by split <;> simp only [hPosR,le_refl]
  cross neg a c := by
    by_cases h : neg = sign
    · simpa only [if_pos h] using hCross a c
    · simp only [if_neg h,map_zero,acceptedL1,Pi.zero_apply,norm_zero,Finset.sum_const_zero,Real.sqrt_zero,
        mul_zero,le_refl]

/-- A rejected original source cell needs no downstream graph
estimate and contributes zero to both signed frame sums. -/
def OriginalPristineProfileCellBounds.of_rejected {O F L : Type*} [Fintype O] [Fintype F] [Fintype L]
    (literal : Bool → O → ℂ) (target : O → ℝ) (error refL refR : ℝ)
    (hZero : ∀ neg, literal neg = 0) (hL : 0 ≤ refL) (hR : 0 ≤ refR) :
    OriginalPristineProfileCellBounds (F := F) (L := L) literal target error refL refR :=
  OriginalPristineProfileCellBounds.of_sign literal target error refL refR false (fun _ _ => 0) (fun _ => 0) (fun _ => 0)
    (by simp only [hZero,Finset.sum_const_zero]) (fun neg _ => hZero neg)
    (fun _ => by simpa only [Finset.sum_const_zero] using hL) (fun _ => by simpa only [Finset.sum_const_zero] using hR)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => by
      simp only [map_zero,acceptedL1,Pi.zero_apply,norm_zero,Finset.sum_const_zero,Real.sqrt_zero,mul_zero,le_refl])

private theorem cvqcPrivate5_recordedFrameMean_nonneg {U B I A Q : Type*}
    [Fintype U] [Fintype B] [Fintype I] [Fintype A] [Fintype Q]
    (scale : ℝ) (hScale : 0 ≤ scale) (pass : B → Prop) (value : U → B → I → A → Q → ℝ)
    (hPos : ∀ u a i θ τ, pass a → 0 ≤ value u a i θ τ) :
    0 ≤ graphRecordedFrameMean scale pass value := by
  unfold graphRecordedFrameMean
  apply smul_nonneg hScale
  apply smul_nonneg (by positivity)
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun a _ => ?_
  by_cases h : pass a
  · simp only [if_pos h]
    refine Finset.sum_nonneg fun i _ => smul_nonneg (by positivity) (Finset.sum_nonneg fun θ _ => ?_)
    exact smul_nonneg (by positivity) (Finset.sum_nonneg fun τ _ => hPos u a i θ τ h)
  · simp only [if_neg h,le_refl]

/-- Use the fixed-public signed graph/forest estimate inside the
literal recorded frame mean. The input identity is the exact
profile sum over the full original ranked roster. -/
noncomputable def OriginalPristineProfileCellBounds.of_recordedMeans {O F L U B I A Q : Type*}
    [Fintype O] [Fintype F] [Fintype L] [Fintype U] [Fintype B] [Fintype I] [Fintype A] [Fintype Q]
    (literal : Bool → O → ℂ) (target : O → ℝ) (error refL refR : ℝ) (sign : Bool) (scale : ℝ)
    (hScale : 0 ≤ scale) (pass : B → Prop) (hError : 0 ≤ error)
    (row : F × L → F × L → U → B → I → A → Q → O → ℂ)
    (left right : F × L → U → B → I → A → Q → ℝ)
    (hRead : literal sign = ∑ a : F × L, ∑ c : F × L, graphRecordedFrameMean scale pass (row a c))
    (hSkipped : ∀ neg, neg ≠ sign → literal neg = 0)
    (hLeft : ∀ frame, (∑ ν : L, graphRecordedFrameMean scale pass (left (frame,ν))) ≤ refL)
    (hRight : ∀ frame, (∑ ν : L, graphRecordedFrameMean scale pass (right (frame,ν))) ≤ refR)
    (hPosL : ∀ f u a i θ τ, pass a → 0 ≤ left f u a i θ τ)
    (hPosR : ∀ f u a i θ τ, pass a → 0 ≤ right f u a i θ τ)
    (hCross : ∀ f g u a i θ τ, pass a → acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (row f g u a i θ τ)) ≤
      error * Real.sqrt (left f u a i θ τ * right g u a i θ τ)) :
    OriginalPristineProfileCellBounds (F := F) (L := L) literal target error refL refR :=
  OriginalPristineProfileCellBounds.of_sign literal target error refL refR sign
    (fun f g => graphRecordedFrameMean scale pass (row f g))
    (fun f => graphRecordedFrameMean scale pass (left f)) (fun g => graphRecordedFrameMean scale pass (right g))
    hRead hSkipped hLeft hRight
    (fun f => cvqcPrivate5_recordedFrameMean_nonneg scale hScale pass (left f) (hPosL f))
    (fun g => cvqcPrivate5_recordedFrameMean_nonneg scale hScale pass (right g) (hPosR g))
    (fun f g => graphRecordedFrameMean_centered_le scale hScale pass (fun o => (target o : ℂ))
      (row f g) (left f) (right g) error hError (hPosL f) (hPosR g) (hCross f g))

def nativePristineRankedProfileCellRequirements {S : QFHEScheme} {b : ℕ}
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (cvqcPrivate5_K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cvqcPrivate5_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (target : Qubits width → ℝ) (error : ℝ)
    (Result : Prop → Prop → Prop → Prop) : Prop :=
    let x := commonInput lam C
    let boundary := (offset x).length
    let suffixCap := (suffix x).length
    let source := family lam C
    let tape := protocolNativePristineRankedProfileTape source b lam C suffixCap boundary T
    let plans (i : Fin T.card → Bool) := protocolRosterPlansFromTape lam C boundary (tape i)
    let p (i : Fin T.card → Bool) := protocolPreparationFrontSetup source b lam C suffixCap (plans i)
    let valid (i : Fin T.card → Bool) := protocolPreparationFrontSetup_valid source b lam C suffixCap (plans i)
    let fit (i : Fin T.card → Bool) :=
      (protocolPreparationPublicSetup_sameSizes source b lam C suffixCap (plans i)
        (protocolRosterPlansFromTape_geometry lam C boundary (tape i))).1
    let hK (i : Fin T.card → Bool) : cvqcPrivate5_K lam C = (p i).side*(p i).side := congrArg (fun n : ℕ => n*n) (fit i)
    let _ : ∀ i : Fin T.card → Bool, NeZero (p i).side := fun i => ⟨(valid i).2.2.2.1.ne'⟩
    let hSize (i : Fin T.card → Bool) : cvqcPrivate5_M lam C ≤ (p i).side*(p i).side := hK i ▸ protocolPreparationPublic_fits lam C
    let N (i : Fin T.card → Bool) := rspAttemptCount (p i).calibration (cvqcPrivate5_K lam C) (p i).defect
    let hModes (i : Fin T.card → Bool) := (valid i).2.2.2.2.trans (hK i).symm
    let hGeo (i : Fin T.card → Bool) := protocolRosterPlansFromTape_geometry lam C boundary (tape i)
    let hPlaced (i : Fin T.card → Bool) : mbqcPlanVertices (plans i) ≤ cvqcPrivate5_K lam C :=
      (congrArg mbqcVertexCount (hGeo i)).le.trans (protocolPreparationPublic_fits lam C)
    let eq (i : Fin T.card → Bool) := originalGraphSourceEquator (plans i) (hPlaced i) T (originalGraphProfileEquatorial T i)
    let co (i : Fin T.card → Bool) := originalGraphSourceComp (plans i) (hPlaced i) T (originalGraphProfileEquatorial T i)
    let F (i : Fin T.card → Bool) := originalGraphProfileFrames (plans i) (hPlaced i) T i
    let _L (i : Fin T.card → Bool) := F i × cvqcPrivate5_Labels (eq i).card (co i).card
    let _read (Y : Type) (i : Fin T.card → Bool) :=
      NativeSourcePristineGraphRawReader (S := S) (Y := Y) P (p i) (N i) (cvqcPrivate5_K lam C) (cvqcPrivate5_M lam C) (hK i) (hSize i)
        (fun _ => default) reference T f
    let ref (i : Fin T.card → Bool) (right : Bool) :=
      nativeSourcePristineGraphReferenceReader (S := S) P (p i) (N i) (cvqcPrivate5_K lam C) (cvqcPrivate5_M lam C) (hK i) (hSize i) (hModes i)
        (fun _ => default) reference (fun _ => 0) T f right
    let literal (neg : Bool) (i : Fin T.card → Bool) :=
      protocolNativePristineRankedProfileRawReader (S := S) front prior V source b lam C P suffixCap boundary
        (p i) (hK i) (hSize i) reference width T f majority q word neg i
    let _ : ∀ i, Fintype (F i) := fun _ => inferInstance
    let Cell (i : Fin T.card → Bool) := NativeSourcePristineGraphRawCell (S := S) P (p i) (N i) (cvqcPrivate5_K lam C) (cvqcPrivate5_M lam C)
      (hK i) (hSize i) (fun _ => default) reference T f
    let Claim (i : Fin T.card → Bool) (cell : Cell i) :=
      OriginalPristineProfileCellBounds (F := F i) (L := cvqcPrivate5_Labels (eq i).card (co i).card)
        (fun neg => cell.eval (literal neg i)) target error
        ((2 : ℝ)^T.card * cell.eval (ref i false)) ((2 : ℝ)^T.card * cell.eval (ref i true))
    let occurs (i : Fin T.card → Bool) := ∃ r : cvqcPrivate5_Roster lam C,
      protocolNativePristineRankedRosterProfile source b lam C suffixCap boundary T r = i
    Result (∀ (arm : Bool) i setup,
      let marked := nativeSourceCastFamily (hModes i).symm T f
      nativeSourceCanonicalPristineMixedReferenceMass (S := S) P (p i) (N i) ((hModes i).trans (hK i))
        setup (fun _ => default) reference (fun _ => 0) marked.1 marked.2 arm ≤ 1)
    (∀ (i : Fin T.card → Bool) (cell : Cell i), (cell.minority : ℝ) < cvqcPrivate5_cutoff lam C → Nonempty (Claim i cell))
    (∀ (i : Fin T.card → Bool), occurs i → ∀ (cell : Cell i), (cell.minority : ℝ) < cvqcPrivate5_cutoff lam C → Nonempty (Claim i cell))

/-- The certified physical graph and forest calculation supplies one
local bound at each admitted source cell and original mode profile. -/
def ProtocolNativePristineRankedPhysicalProfileCellWitnesses {S : QFHEScheme} {b : ℕ}
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (cvqcPrivate5_K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cvqcPrivate5_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (target : Qubits width → ℝ) (error : ℝ) : Prop :=
  nativePristineRankedProfileCellRequirements (S := S) (b := b) front prior V suffix offset family
    lam C P reference width T f majority q word target error (fun _ witnesses _ => witnesses)

/-- Only mode profiles that occur in the original ranked roster need
a physical graph and forest certificate. -/
def ProtocolNativePristineRankedAttainedProfileCellWitnesses {S : QFHEScheme} {b : ℕ}
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (cvqcPrivate5_K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cvqcPrivate5_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (target : Qubits width → ℝ) (error : ℝ) : Prop :=
  nativePristineRankedProfileCellRequirements (S := S) (b := b) front prior V suffix offset family
    lam C P reference width T f majority q word target error (fun _ _ witnesses => witnesses)

/-- Both positive source arms obey the original unit budget at each
actual profile tape and each unaveraged source setup. -/
def ProtocolNativePristineRankedPhysicalProfileReferenceNormalized {S : QFHEScheme} {b : ℕ}
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (cvqcPrivate5_K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cvqcPrivate5_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (target : Qubits width → ℝ) (error : ℝ) : Prop :=
  nativePristineRankedProfileCellRequirements (S := S) (b := b) front prior V suffix offset family
    lam C P reference width T f majority q word target error (fun normalized _ _ => normalized)

/-- On each admitted shared source cell, use the actual marked
profile's paired graph estimate together with its original reference
weights, then evaluate the full exact source fold. -/
def ProtocolNativePristineRankedPhysicalProfileCellAssembly {S : QFHEScheme} {b : ℕ}
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (cvqcPrivate5_K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cvqcPrivate5_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (target : Qubits width → ℝ) (error : ℝ) : Prop :=
  nativePristineRankedProfileCellRequirements (S := S) (b := b) front prior V suffix offset family
    lam C P reference width T f majority q word target error fun normalized witnesses _ =>
      normalized → witnesses →
        ProtocolNativePristineRankedLocalProfileEstimate S b front prior V suffix offset family lam C P reference width
          T f majority q word target error

/-- The original raw source fold accepts a proof on each packed cell.
Its two exact sign sectors use one and the same chosen local estimate. -/
theorem protocolNativePristineRankedLocalProfileEstimate_fromCells {S : QFHEScheme} {b : ℕ}
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (cvqcPrivate5_K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cvqcPrivate5_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (target : Qubits width → ℝ) (error : ℝ)
    (hError : 0 ≤ error) :
    ProtocolNativePristineRankedPhysicalProfileCellAssembly (S := S) (b := b) front prior V suffix offset family
      lam C P reference width T f majority q word target error := by
  unfold ProtocolNativePristineRankedPhysicalProfileCellAssembly nativePristineRankedProfileCellRequirements
  intro x boundary suffixCap source tape plans p valid fit hK inst hSize N hModes hGeo hPlaced eq co F L read ref literal
    finite Cell Claim occurs hNorm hCells
  let _ : ∀ i : Fin T.card → Bool, NeZero (p i).side := inst
  let _ : ∀ i : Fin T.card → Bool, Fintype (F i) := finite
  let select (i : Fin T.card → Bool) (cell : Cell i) :=
    if h : (cell.minority : ℝ) < cvqcPrivate5_cutoff lam C then some (hCells i cell h).some else none
  have hChoose (i : Fin T.card → Bool) (cell : Cell i) (small : (cell.minority : ℝ) < cvqcPrivate5_cutoff lam C) :
      select i cell = some (hCells i cell small).some := dif_pos small
  let out (neg : Bool) (i : Fin T.card → Bool) (a c : L i) : read (Qubits width → ℂ) i :=
    fun bg full outside raw outTags unchecked tail s tags =>
      ((select i ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩).map (fun R => R.output neg a c)).getD 0
  let left (neg : Bool) (i : Fin T.card → Bool) (a : L i) : read ℝ i :=
    fun bg full outside raw outTags unchecked tail s tags =>
      ((select i ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩).map (fun R => R.left neg a)).getD 0
  let right (neg : Bool) (i : Fin T.card → Bool) (c : L i) : read ℝ i :=
    fun bg full outside raw outTags unchecked tail s tags =>
      ((select i ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩).map (fun R => R.right neg c)).getD 0
  have hGeneral := protocolNativePristineRankedLocalProfileEstimate_of_graphRaw (S := S) (b := b) front prior V suffix offset family
    lam C P reference width T f majority q word target error hError
  unfold ProtocolNativePristineRankedPhysicalProfileBounds at hGeneral
  refine hGeneral out left right hNorm ?_ ?_ ?_ ?_ ?_ ?_
  · intro neg i bg full outside raw outTags unchecked tail s tags marks h
    let cell : Cell i := ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩
    have small : (NativeSourcePristineGraphRawCell.minority (⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ : Cell i) : ℝ) < cvqcPrivate5_cutoff lam C := h
    have useCell := hChoose i ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ small
    simpa only [out,useCell,Option.map_some,Option.getD_some,cell,NativeSourcePristineGraphRawCell.eval] using (hCells i cell small).some.readout neg
  · intro i frame bg full outside raw outTags unchecked tail s tags marks h
    let cell : Cell i := ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩
    have small : (NativeSourcePristineGraphRawCell.minority (⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ : Cell i) : ℝ) < cvqcPrivate5_cutoff lam C := h
    have useCell := hChoose i ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ small
    simpa only [left,useCell,Option.map_some,Option.getD_some,cell,NativeSourcePristineGraphRawCell.eval] using (hCells i cell small).some.left_av frame
  · intro i frame bg full outside raw outTags unchecked tail s tags marks h
    let cell : Cell i := ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩
    have small : (NativeSourcePristineGraphRawCell.minority (⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ : Cell i) : ℝ) < cvqcPrivate5_cutoff lam C := h
    have useCell := hChoose i ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ small
    simpa only [right,useCell,Option.map_some,Option.getD_some,cell,NativeSourcePristineGraphRawCell.eval] using (hCells i cell small).some.right_av frame
  · intro neg i a bg full outside raw outTags unchecked tail s tags marks h
    let cell : Cell i := ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩
    have small : (NativeSourcePristineGraphRawCell.minority (⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ : Cell i) : ℝ) < cvqcPrivate5_cutoff lam C := h
    have useCell := hChoose i ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ small
    simpa only [left,useCell,Option.map_some,Option.getD_some,cell,NativeSourcePristineGraphRawCell.eval] using (hCells i cell small).some.left_nonneg neg a
  · intro neg i c bg full outside raw outTags unchecked tail s tags marks h
    let cell : Cell i := ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩
    have small : (NativeSourcePristineGraphRawCell.minority (⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ : Cell i) : ℝ) < cvqcPrivate5_cutoff lam C := h
    have useCell := hChoose i ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ small
    simpa only [right,useCell,Option.map_some,Option.getD_some,cell,NativeSourcePristineGraphRawCell.eval] using (hCells i cell small).some.right_nonneg neg c
  · intro neg i a c bg full outside raw outTags unchecked tail s tags marks h
    let cell : Cell i := ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩
    have small : (NativeSourcePristineGraphRawCell.minority (⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ : Cell i) : ℝ) < cvqcPrivate5_cutoff lam C := h
    have useCell := hChoose i ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ small
    simpa only [out,left,right,useCell,Option.map_some,Option.getD_some,cell,NativeSourcePristineGraphRawCell.eval] using (hCells i cell small).some.cross neg a c

/-- Profiles absent from the original rank law have zero literal
readout. The attained-profile certificates therefore suffice for
all cells in the exact rank fold. -/
theorem protocolNativePristineRankedProfileCellWitnesses_of_attained {S : QFHEScheme} {b : ℕ}
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (cvqcPrivate5_K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cvqcPrivate5_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (target : Qubits width → ℝ) (error : ℝ) :
    ProtocolNativePristineRankedAttainedProfileCellWitnesses (S := S) (b := b) front prior V suffix offset family
      lam C P reference width T f majority q word target error →
    ProtocolNativePristineRankedPhysicalProfileCellWitnesses (S := S) (b := b) front prior V suffix offset family
      lam C P reference width T f majority q word target error := by
  intro attained
  unfold ProtocolNativePristineRankedPhysicalProfileCellWitnesses nativePristineRankedProfileCellRequirements
  intro x boundary suffixCap source tape plans p valid fit hK inst hSize N hModes hGeo hPlaced eq co F L read ref literal
    finite Cell Claim occurs i cell small
  let _ : ∀ i : Fin T.card → Bool, NeZero (p i).side := inst
  let _ : ∀ i : Fin T.card → Bool, Fintype (F i) := finite
  by_cases hOccurs : occurs i
  · exact attained i hOccurs cell small
  · have hZero (neg : Bool) : cell.eval (literal neg i) = 0 := by
      let Reader := read (Qubits width → ℂ) i
      let evaluate (r : Reader) := cell.eval r
      let blank : Reader := fun _ _ _ _ _ _ _ _ _ => 0
      have hNone : literal neg i = blank := protocolNativePristineRankedProfileRawReader_empty (S := S) front prior V source b lam C P suffixCap boundary
        (p i) (hK i) (hSize i) reference width T f majority q word neg i hOccurs
      have hBlank : evaluate blank = 0 := rfl
      exact (congrArg evaluate hNone).trans hBlank
    have hRef (right : Bool) : 0 ≤ (2 : ℝ)^T.card * cell.eval (ref i right) := by
      apply mul_nonneg (by positivity)
      rcases cell with ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩
      exact nativeSourcePristineGraphReferenceReader_nonneg (S := S) P (p i) (N i) (cvqcPrivate5_K lam C) (cvqcPrivate5_M lam C) (hK i) (hSize i)
        (hModes i) (fun _ => default) reference (fun _ => 0) T f right bg full outside raw outTags unchecked tail s tags
    exact ⟨OriginalPristineProfileCellBounds.of_rejected (fun neg => cell.eval (literal neg i)) target error _ _ hZero
      (hRef false) (hRef true)⟩

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineRankedCanonicalRecorded


set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 14600
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

attribute [local irreducible] protocolPreparationPublicSetup protocolPreparationGeometry protocolCoinPrecision protocolScale
  protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput TargetCircuit.encode

private abbrev cvqcPrivate6_Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)
private abbrev cvqcPrivate6_K (lam : ℕ) (C : TargetCircuit) :=
  (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
private abbrev cvqcPrivate6_M (lam : ℕ) (C : TargetCircuit) := mbqcVertexCount (protocolPreparationGeometry lam C)
private abbrev cvqcPrivate6_cutoff (lam : ℕ) (C : TargetCircuit) := 256*(8*protocolScale lam C.encode.length)

/-- Apply the authenticated original callback to one shared raw cell
at its exact roster. The failed score gives zero for the shared
reader. The admitted callback applies to that very same reader. The returned
proof has the exact record-specific proposition carried with it. -/
noncomputable def protocolNativePristineRankedRosterRawReader_recorded
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset geometry physicalBase : Str → Str}
    {pubFamily : ℕ → TargetCircuit → PublicSource}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (referenceTape : Str)
    (p : RSPPublicSetup) [NeZero p.side] (hK : cvqcPrivate6_K lam C = p.side*p.side) (hSize : cvqcPrivate6_M lam C ≤ p.side*p.side)
    (hp : p = protocolPreparationFrontSetup (pubFamily lam C) b lam C (suffix (commonInput lam C)).length
      (protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length referenceTape))
    (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (cvqcPrivate6_K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cvqcPrivate6_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) (roster : cvqcPrivate6_Roster lam C) (Result : Prop) {retainWitness : Bool}
    (hRecorded : ProtocolNativePristineCanonicalRawCellRecorded (S := S) (b := b) (front := front) (prior := prior) (V := V)
      (suffix := suffix) (pubFamily := pubFamily) hLayout P lam C (fun s => nativeOutputWord width (some s))
      (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length roster) reference q Result true retainWitness)
    (advice : RSPPreparedSourceAdvice S p.security p.depth (V.msgBound (commonInput lam C)))
    (hCode : p.evalCode = sourceCircuit.code) {packetSize data gates reports : ℕ}
    (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hReport : reports ≤ V.msgBound (commonInput lam C)) (hNine : 9 ≤ V.msgBound (commonInput lam C))
    (cell : NativeSourcePristineGraphRawCell (S := S) P p (rspAttemptCount p.calibration (cvqcPrivate6_K lam C) p.defect)
      (cvqcPrivate6_K lam C) (cvqcPrivate6_M lam C) hK hSize (fun _ => default) reference T f)
    (hSmall : cell.minority ≤ cvqcPrivate6_cutoff lam C) : {claim : Prop // claim} :=
  let x := commonInput lam C
  let boundary := (offset x).length
  let suffixCap := (suffix x).length
  let N := rspAttemptCount p.calibration (cvqcPrivate6_K lam C) p.defect
  let tape := protocolNativePristineRankedRosterTape lam C boundary roster
  let plans := protocolRosterPlansFromTape lam C boundary tape
  let actual := protocolPreparationFrontSetup (pubFamily lam C) b lam C suffixCap plans
  let book : RSPPublicSetup := {p with modes := actual.modes}
  let valid := protocolPreparationFrontSetup_valid (pubFamily lam C) b lam C suffixCap plans
  let hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
  let hSide := (protocolPreparationPublicSetup_sameSizes (pubFamily lam C) b lam C suffixCap plans hGeo).1
  let hModes : book.modes.length = cvqcPrivate6_K lam C := valid.2.2.2.2.trans (congrArg (fun n : ℕ => n*n) hSide).symm
  let hGrid := hModes.trans hK
  let hPlace : mbqcPlanVertices plans ≤ book.side*book.side := (congrArg mbqcVertexCount hGeo).le.trans hSize
  let N' := rspAttemptCount book.calibration book.modes.length book.defect
  let hN : N = N' := congrArg (fun n => rspAttemptCount p.calibration n p.defect) hModes.symm
  let hm : cvqcPrivate6_M lam C = mbqcPlanVertices plans := (congrArg mbqcVertexCount hGeo).symm
  let _ : NeZero book.side := inferInstanceAs (NeZero p.side)
  let marked := nativeSourceCastFamily hModes.symm T f
  let actualWord := nativeSourceCastFamilyReply hModes.symm T f word
  let after := List.ofFn (encodePreparationCoins (protocolPreparationCoinSlots lam C)
    (protocolCoinPrecision (protocolScale lam C.encode.length)) roster.1 roster.2)
  let rankRead := protocolNativePristineRankedRosterRawReader (S := S) front prior V (pubFamily lam C) b lam C P
    suffixCap boundary p hK hSize reference width T f majority q word neg roster
  let hRank := protocolNativePristineRankedRosterRawReader_originalCell (S := S) front prior V (pubFamily lam C) b lam C P
    suffixCap boundary referenceTape p hK hSize hp reference width T f majority q word neg roster
  let moved := nativeSourcePristineGraphRawCell_originalBook (S := S) P p hN hm hK hSize book.modes hModes
    (fun _ _ => default) reference T f cell
  let m := mbqcPlanVertices plans
  let cipher : Fin N' → RSPAttemptCipherCoins S book.security book.depth := fun _ => default
  let read (later : Str) (o : Qubits width) := protocolNativePristineRankedPhysicalRawReader (S := S) front prior V lam C P book N' m
    (cvqcPrivate6_K lam C) hModes.symm hGrid plans hPlace later width T f majority q word neg o
  let rawRecord := hRecorded book hRank.1.1
  let advisedRecord := @rawRecord advice hCode packetSize data gates reports hPackets hReport hNine
  let bg := moved.1
  let full := moved.2.1
  let fields := moved.2.2
  let outside := fields.1
  let raw := fields.2.1
  let outTags := fields.2.2.1
  let unchecked := fields.2.2.2.1
  let tail := fields.2.2.2.2.1
  let copied := fields.2.2.2.2.2.1
  let tags := fields.2.2.2.2.2.2
  let pick := nativeSourcePristineGraphPick book N' book.modes.length cipher bg
  let windows := rspSourceKeepWindows pick (book.side*book.side) N'
  let marks := marked.1.map ((rspTagVertexOrder book.side).trans (finCongr hGrid.symm)).symm.toEmbedding
  let family (i : Fin windows.before.length) :=
    if h : Fin.cast (full.trans hGrid.symm) i ∈ marked.1 then
      some (marked.2 ⟨Fin.cast (full.trans hGrid.symm) i,h⟩) else none
  let hMarked := (nativeSourceLowCanonicalGraphFamily (d := marked.1.card+1) pick hGrid full marked.1
    (Nat.lt_succ_self _) marked.2).2.1
  let hRawMarked := nativeSourceCanonicalRawCell_family_marked marked.1 marked.2 (full.trans hGrid.symm)
  let orientation := nativeSourceCopiedOrientation marks copied
  let small : tagMinority marks orientation ≤ cvqcPrivate6_cutoff lam C := (hRank.2 cell).1.trans_le hSmall
  let recorded := advisedRecord hPlace bg cipher full marks marked.1 majority actualWord neg copied tags
    family hMarked hRawMarked outside raw outTags unchecked tail small
  let observation := recorded (cell.eval rankRead) (by
    intro o
    have hRankEq := (hRank.2 cell).2 o
    let eval (later : Str) := nativeSourcePristineGraphModeCellReader (S := S) P book N' book.modes.length m
      hGrid hPlace book.modes rfl cipher reference (fun _ => 0) marked.1 marked.2 (read later o)
      bg full outside raw outTags unchecked tail copied tags
    have hAfter : after = tape.drop boundary := hRank.1.2.symm
    have hSuffix := congrArg eval hAfter
    have hCanonical := nativeSourcePristineGraphModeCellReader_canonicalCell (S := S) P book N' m hGrid hPlace reference cipher
      marked.1 marked.2 (read (tape.drop boundary) o) bg full outside raw outTags unchecked tail copied tags
    exact hRankEq.trans (hSuffix.trans hCanonical))
  ⟨_, observation⟩

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphHiddenSlices


set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate7_Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev cvqcPrivate7_Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

/-- In a common selected chart, the positive forest premise for the
literal pair cells follows from the hidden-averaged centered bound on
each gated decoded word and each pair of discarded words. -/
theorem originalRankedGraphPositiveForestBound_of_hiddenSlices {A O S X : Type*}
    [Fintype A] [Fintype O] [Fintype S] [DecidableEq S] [Fintype X]
    {P : Prover} {p : List MBQCCopyPlan} {cap start : ℕ}
    (master : MBQCOriginalRankedGraphRecord P p S cap start) (f : master.LiteralPhysicalPath)
    (plans : X → List MBQCCopyPlan) (cell : ∀ x, OriginalRankedGraphPairCell master A O (plans x))
    (selected : A ↪ cvqcPrivate7_Rows p)
    (hSelected : ∀ x a, mbqcOriginalRosterGeometryRows (cell x).geometry (selected a) = (cell x).selected a)
    (leftFrame rightFrame : ℕ → Bool) (η : S → ℂ) (target : O → ℂ) (err : ℝ) (hErr : 0 ≤ err)
    (support : Finset (Fin p.length)) :
    let _ : Fintype (cvqcPrivate7_Drop selected) := Fintype.ofFinite _
    let _ : DecidableEq (cvqcPrivate7_Drop selected) := Classical.decEq _
    let Discard := cvqcPrivate7_Drop selected → Bool
    let raw := master.onPath f.1 f.2.1 f.2.2
    let D := MBQCOriginalDecodedWords raw.width 0 raw.count
    let record (x : X) := raw.transport (cell x).geometry
    let copies (x : X) := mbqcOriginalRosterGeometryCopies (cell x).geometry
    let rows (x : X) := mbqcOriginalRosterGeometryRows (cell x).geometry
    let cipher (x : X) := (Equiv.arrowCongr (rows x) (Equiv.refl Bool)).symm
    let decoded (x : X) := Equiv.cast (raw.decodedWords_geometry (cell x).geometry)
    let discarded (x : X) := mbqcOriginalTerminalDiscardedWordsEquiv (rows x) selected (cell x).selected (hSelected x)
    let left (x : X) (i : Fin p.length) :=
      (record x).copyVector (cell x).columns leftFrame (cell x).left (copies x i)
    let right (x : X) (i : Fin p.length) :=
      (record x).copyVector (cell x).columns rightFrame (cell x).right (copies x i)
    let polarized (phase : support → Fin 4) (x : X) := copywisePolarizedVector support (left x) (right x) phase
    let keep (x : X) := (record x).pairedClearPass (cell x).columns (cell x).left (cell x).right leftFrame rightFrame η
    let slice (phase : support → Fin 4) (N : Matrix (Qubits P.n) (cvqcPrivate7_Rows p → Bool) ℂ)
        (x : X) (d : D) (a z : Discard) :=
      (record x).recordedTensorGatedSlice (copies x) (cell x).selected (cipher x) (keep x) ((cell x).guardedObserver f)
        (polarized phase x) N (decoded x d) (discarded x a) (discarded x z)
    (∀ phase N d a z, acceptedL1 (centerAccepted target ((Fintype.card X : ℂ)⁻¹ • ∑ x : X, (slice phase N x d a z).1)) ≤
      (2*err) * ((Fintype.card X : ℝ)⁻¹ * ∑ x : X, (slice phase N x d a z).2)) →
    originalRankedGraphPositiveForestBound master f plans cell leftFrame rightFrame η target err support := by
  intro _ _ Discard raw D record copies rows cipher decoded discarded left right polarized keep slice hSlice
  unfold originalRankedGraphPositiveForestBound
  intro raw' record' copies' cipher' left' right' keep' read phase N vec
  have hNorm (x : X) (i : Fin p.length) : ‖polarized phase x i‖ ≤ 1 :=
    (record x).polarizedRecordedCopyVector_norm_le (copies x) (cell x).columns (cell x).left (cell x).right
      leftFrame rightFrame support phase i
  exact raw.transportedRecordedTensorRead_centered_of_hiddenSlices plans (fun x => (cell x).geometry)
    selected (fun x => (cell x).selected) hSelected keep (fun x => (cell x).guardedObserver f)
    (polarized phase) hNorm N target (2*err) (by positivity) (hSlice phase N)

/-- In each fixed ciphertext slice, keep the graph and clear
refinements inside the hidden physical forest bound on the literal
polarized pair cells. -/
theorem originalRankedGraphPositiveForestBound_of_hiddenCipherSlices {A O S X : Type*}
    [Fintype A] [Fintype O] [Fintype S] [DecidableEq S] [Fintype X]
    {P : Prover} {p : List MBQCCopyPlan} {cap start : ℕ}
    (master : MBQCOriginalRankedGraphRecord P p S cap start) (f : master.LiteralPhysicalPath)
    (plans : X → List MBQCCopyPlan) (cell : ∀ x, OriginalRankedGraphPairCell master A O (plans x))
    (selected : A ↪ cvqcPrivate7_Rows p)
    (hSelected : ∀ x a, mbqcOriginalRosterGeometryRows (cell x).geometry (selected a) = (cell x).selected a)
    (leftFrame rightFrame : ℕ → Bool) (η : S → ℂ) (target : O → ℂ) (err : ℝ)
    (support : Finset (Fin p.length)) :
    let _ : Fintype (cvqcPrivate7_Drop selected) := Fintype.ofFinite _
    let _ : DecidableEq (cvqcPrivate7_Drop selected) := Classical.decEq _
    let Discard := cvqcPrivate7_Drop selected → Bool
    let raw := master.onPath f.1 f.2.1 f.2.2
    let D := MBQCOriginalDecodedWords raw.width 0 raw.count
    let record (x : X) := raw.transport (cell x).geometry
    let copies (x : X) := mbqcOriginalRosterGeometryCopies (cell x).geometry
    let rows (x : X) := mbqcOriginalRosterGeometryRows (cell x).geometry
    let cipher (x : X) := (Equiv.arrowCongr (rows x) (Equiv.refl Bool)).symm
    let decoded (x : X) := Equiv.cast (raw.decodedWords_geometry (cell x).geometry)
    let discarded (x : X) := mbqcOriginalTerminalDiscardedWordsEquiv (rows x) selected (cell x).selected (hSelected x)
    let left (x : X) (i : Fin p.length) :=
      (record x).copyVector (cell x).columns leftFrame (cell x).left (copies x i)
    let right (x : X) (i : Fin p.length) :=
      (record x).copyVector (cell x).columns rightFrame (cell x).right (copies x i)
    let polarized (phase : support → Fin 4) (x : X) := copywisePolarizedVector support (left x) (right x) phase
    let keep (x : X) := (record x).pairedClearPass (cell x).columns (cell x).left (cell x).right leftFrame rightFrame η
    let G (N : Matrix (Qubits P.n) (cvqcPrivate7_Rows p → Bool) ℂ) (z : Discard) :=
      N.submatrix id (mbqcOriginalTerminalMergedWord selected z)
    let slice (phase : support → Fin 4) (N : Matrix (Qubits P.n) (cvqcPrivate7_Rows p → Bool) ℂ)
        (x : X) (d : D) (a z : Discard) :=
      (record x).recordedTensorGatedSlice (copies x) (cell x).selected (cipher x) (keep x) ((cell x).guardedObserver f)
        (polarized phase x) N (decoded x d) (discarded x a) (discarded x z)
    (∀ phase N z, acceptedL1
      (centerAccepted target ((Fintype.card X : ℂ)⁻¹ • ∑ x : X, ∑ d : D, ∑ a : Discard, (slice phase N x d a z).1)) ≤
      (2*err) * graphEffectiveCipherMass (G N z)) →
    originalRankedGraphPositiveForestBound master f plans cell leftFrame rightFrame η target err support := by
  intro _ _ Discard raw D record copies rows cipher decoded discarded left right polarized keep G slice hSlice
  unfold originalRankedGraphPositiveForestBound
  intro raw' record' copies' cipher' left' right' keep' read phase N vec
  exact raw.transportedRecordedTensorRead_centered_of_hiddenCipherSlices plans (fun x => (cell x).geometry)
    selected (fun x => (cell x).selected) hSelected keep (fun x => (cell x).guardedObserver f)
    (polarized phase) N target (2*err) (hSlice phase N)

/-- Conditional positive bounds give the full roster bound after
reindexing the exact original uniform law into its background and
hidden coordinates. -/
theorem originalRankedGraphPositiveForestBound_of_fibers {A O S X B Y : Type*}
    [Fintype A] [Fintype O] [Fintype S] [DecidableEq S] [Fintype X] [Fintype B] [Fintype Y]
    {P : Prover} {p : List MBQCCopyPlan} {cap start : ℕ}
    (master : MBQCOriginalRankedGraphRecord P p S cap start) (f : master.LiteralPhysicalPath)
    (plans : X → List MBQCCopyPlan) (cell : ∀ x, OriginalRankedGraphPairCell master A O (plans x))
    (leftFrame rightFrame : ℕ → Bool) (η : S → ℂ) (target : O → ℂ) (err : ℝ) (hErr : 0 ≤ err)
    (support : Finset (Fin p.length)) (E : X ≃ B × Y)
    (hFiber : ∀ b : B, originalRankedGraphPositiveForestBound master f
      (fun y => plans (E.symm (b,y))) (fun y => cell (E.symm (b,y))) leftFrame rightFrame η target err support) :
    originalRankedGraphPositiveForestBound master f plans cell leftFrame rightFrame η target err support := by
  unfold originalRankedGraphPositiveForestBound
  intro raw record copies cipher left right keep read phase N vec
  let out (x : X) := read x (copywiseOuterProduct (vec x) (vec x))
    (Matrix.vecMulVec (ciphertextCoefficients N) (star (ciphertextCoefficients N)))
  let row (b : B) := (Fintype.card Y : ℂ)⁻¹ • ∑ y : Y, out (E.symm (b,y))
  let bound := 2*err*graphEffectiveCipherMass N
  have hRegroup : ((Fintype.card X : ℂ)⁻¹ • ∑ x : X, out x) =
      (Fintype.card B : ℂ)⁻¹ • ∑ b : B, row b :=
    nativeMBQCUniform_reindex_split E out (fun b y => out (E.symm (b,y))) (fun _ _ => rfl)
  have hLocal (b : B) : acceptedL1 (centerAccepted target (row b)) ≤ bound := hFiber b phase N
  have hNonneg : 0 ≤ bound := by
    unfold bound graphEffectiveCipherMass bornWeight
    positivity
  change acceptedL1 (centerAccepted target ((Fintype.card X : ℂ)⁻¹ • ∑ x : X, out x)) ≤ bound
  rw [hRegroup]
  refine (nativePhysicalCentered_average_le target row (fun _ => bound) hLocal).trans ?_
  by_cases hB : Fintype.card B = 0
  · simpa only [hB,Nat.cast_zero,inv_zero,zero_mul] using hNonneg
  · have hNonzero : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast hB
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hNonzero,one_mul,le_rfl]

/-- The visible preparation replies draw from the same ciphertext
budget after the joint hidden graph and forest estimate. -/
theorem originalRankedGraphHiddenRows_centered {X D A V O : Type*}
    [Fintype X] [Fintype D] [Fintype A] [Fintype V] [Fintype O]
    (target : O → ℂ) (out : X → D → A → O → ℂ) (visible : V → X → D → A → O → ℂ)
    (budget : V → ℝ) (err mass : ℝ) (hErr : 0 ≤ err)
    (hOut : ∀ x d a, out x d a = ∑ v, visible v x d a)
    (hBudget : ∑ v, budget v ≤ mass)
    (hVisible : ∀ v, acceptedL1
      (centerAccepted target ((Fintype.card X : ℂ)⁻¹ • ∑ x, ∑ d, ∑ a, visible v x d a)) ≤ 2*err*budget v) :
    acceptedL1 (centerAccepted target ((Fintype.card X : ℂ)⁻¹ • ∑ x, ∑ d, ∑ a, out x d a)) ≤ 2*err*mass := by
  let row (v : V) := (Fintype.card X : ℂ)⁻¹ • ∑ x, ∑ d, ∑ a, visible v x d a
  have hSum : ((Fintype.card X : ℂ)⁻¹ • ∑ x, ∑ d, ∑ a, out x d a) = ∑ v, row v := by
    simp only [hOut,row,Finset.smul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset V))]
  have hTriangle : acceptedL1 (centerAccepted target (∑ v, row v)) ≤
      ∑ v, acceptedL1 (centerAccepted target (row v)) := by
    simp only [acceptedL1,map_sum,Finset.sum_apply]
    exact (Finset.sum_le_sum fun o _ => norm_sum_le _ _).trans_eq Finset.sum_comm
  rw [hSum]
  refine hTriangle.trans ((Finset.sum_le_sum fun v _ => hVisible v).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hBudget (by positivity)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPackedFrameMean


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord Distillation
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate8_Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev cvqcPrivate8_Inputs (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i
private abbrev cvqcPrivate8_Words (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev cvqcPrivate8_Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ
private abbrev cvqcPrivate8_Ref (r m : ℕ) (S : Type*) := Qubits (r*r-m) × S
private abbrev cvqcPrivate8_Frames {p : List MBQCCopyPlan} {e : ℕ} (charged : Fin e ↪ cvqcPrivate8_Inputs p) :=
  MBQCOriginalFourierChoice (fun j : Fin (mbqcPlanEdgeRounds p) => decide (j.val ∈ mbqcOriginalMarkedFrameClocks charged))
private abbrev cvqcPrivate8_Angles (P : Prover) (p : List MBQCCopyPlan) (R : Type*) [Fintype R] [DecidableEq R] (cap start : ℕ) :=
  MBQCOriginalCopyChoices (fun j => (mbqcOriginalRosterCuts p R cap (fun i => p[i].choice.mode)
    (fun k => nativePacketProverStep P (start+k)) j).Angle) 0 (mbqcPlanEdgeRounds p)

/-- The exact canonical recorded readout over one actual roster is
its guarded common packed graph-pair frame mean. The private active
vertex width and the common width are transported together in the
literal paths and physical source arms. -/
theorem protocolNativeGraphOriginalRecordedOutput_commonPairMeans {U A O S I F L : Type*}
    [Fintype U] [Fintype A] [Fintype S] [DecidableEq S] [Fintype I] [Fintype F] [Fintype L] {e z m : ℕ}
    (front : ClassicalVerifier) (P : Prover) (x : Str) (stop cap r : ℕ) [NeZero r]
    {p q : List MBQCCopyPlan} (geometry : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hq : m = mbqcPlanVertices q) (hCols : ∀ i : Fin q.length, 0 < q[i].shape.columns)
    (priorLog : RSPAttemptLog) (ψ : Qubits (mbqcPlanVertices q) → ℂ) (spectator : U → cvqcPrivate8_Ref r (mbqcPlanVertices q) S → ℂ)
    (equator : Fin e ↪ cvqcPrivate8_Inputs q) (comp : Fin z ↪ cvqcPrivate8_Inputs q)
    (K H : cvqcPrivate8_Words e z → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis q (cvqcPrivate8_Ref r (mbqcPlanVertices q) S) 0) ℂ)
    (selected : A ↪ cvqcPrivate8_Rows q) (allowL allowR : cvqcPrivate8_Words e z → Prop)
    (observe : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds q) →
      Path P (stop+1+mbqcPlanEdgeRounds q) (mbqcOriginalTerminalSizes q).sum →
        (A → ZMod 2 × ZMod 2) → cvqcPrivate8_Den P →ₗ[ℂ] (O → ℂ)) (scale : ℝ)
    (frame : F ≃ cvqcPrivate8_Frames equator) (letterL letterR : L ≃ cvqcPrivate8_Words e z) (table : F → ℕ → Bool)
    (hTable : ∀ f, MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds q)
      (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds q) (frame f).val) = table f)
    (pass : Outcome P.steps[stop]? → Prop)
    (hPass : ∀ a, rspTagReplyAccepted r priorLog ((reply P.steps[stop]? a).take cap) = true ↔ pass a) :
    let bell := P.steps[stop]?
    let msg := (rspVerifierTagMessage r priorLog).take cap
    let start := stop+1
    let sense := front.msgBound x
    let R := cvqcPrivate8_Ref r m S
    let Rq := cvqcPrivate8_Ref r (mbqcPlanVertices q) S
    let E := mbqcOriginalRosterInputEquiv q Rq
    let clear (u : U) (v : MBQCOriginalRosterBasis q Rq 0) := ψ (E v).1 * spectator u (E v).2
    let sideL (u : U) (a : Outcome bell) (i : I) (l : L) :=
      mbqcOriginalRosterSourceFourierSide equator comp
        (fun ν => if allowL ν then responseKraus bell msg a * K ν i else 0) (clear u) (letterL l)
    let sideR (u : U) (a : Outcome bell) (i : I) (l : L) :=
      mbqcOriginalRosterSourceFourierSide equator comp
        (fun ν => if allowR ν then responseKraus bell msg a * H ν i else 0) (clear u) (letterR l)
    ∀ (base : MBQCOriginalRankedGraphRecord P p R sense start)
      (left right : U → Outcome bell → I → L → MBQCOriginalRosterCoherentSide P.n q R 0),
    let place := cast (congrArg (fun k => MBQCOriginalRosterCoherentSide P.n q (cvqcPrivate8_Ref r k S) 0) hq)
    (∀ u a i l, pass a → place (left u a i l) = sideL u a i l) →
    (∀ u a i l, pass a → place (right u a i l) = sideR u a i l) →
    let paired (u : U) (a : Outcome bell) (i : I) (angles : cvqcPrivate8_Angles P p R sense start) (τ : cvqcPrivate8_Rows p → ZMod 4)
        (f g : F × L) :=
      let master := MBQCOriginalRankedGraphRecord.forPublicTapes (P := P) (p := p) (S := R) (cap := sense) (start := start) angles τ
      let reader (path : master.LiteralPhysicalPath) := let moved := master.literalPhysicalPathEquiv geometry path
        observe a moved.1 moved.2.2
      let cell : OriginalRankedGraphPairCell master A O q := ⟨geometry,left u a i f.2,right u a i g.2,selected,hCols,true,reader⟩
      fun path : base.LiteralPhysicalPath => cell.output (table f.1) (table g.1) (1 : Matrix R R ℂ) path
    (scale • ((Fintype.card U : ℝ)⁻¹ • ∑ u : U,
      protocolNativeGraphOriginalRecordedOutput front P x stop cap r q hCols priorLog E ψ ψ
        (Matrix.replicateCol Unit (spectator u)) (1 : Matrix Rq Rq ℂ)
        equator comp equator comp K H selected allowL allowR observe)) =
      ∑ f : F × L, ∑ g : F × L, graphRecordedFrameMean scale pass fun u a i θ τ =>
        ∑ path : base.LiteralPhysicalPath, paired u a i θ τ f g path := by
  intro bell msg start sense R Rq E clear sideL sideR base left right place hSidesL hSidesR paired
  subst m
  have hRead := protocolNativeGraphOriginalRecordedOutput_commonFrameMeans front P x stop cap r base geometry hCols priorLog
    E ψ ψ (fun u => Matrix.replicateCol Unit (spectator u)) (1 : Matrix Rq Rq ℂ)
    equator comp equator comp K H selected allowL allowR observe scale frame frame letterL letterR table table hTable hTable pass hPass
  refine hRead.trans ?_
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  apply graphRecordedFrameMean_congr
  intro u a i θ τ ha
  refine Finset.sum_congr rfl fun path _ => ?_
  simp only [Fintype.sum_unique]
  let master := MBQCOriginalRankedGraphRecord.forPublicTapes (P := P) (p := p) (S := R) (cap := sense) (start := start) θ τ
  let carried := (master.onPath path.1 path.2.1 path.2.2).transport geometry
  let moved := master.literalPhysicalPathEquiv geometry path
  let evaluation (l r : MBQCOriginalRosterCoherentSide P.n q R 0) := carried.selectedPairedOutput hCols l r
    (MBQCOriginalCopyChoices.ofFunction (table f.1) 0 carried.count)
    (MBQCOriginalCopyChoices.ofFunction (table g.1) 0 carried.count) selected (1 : Matrix R R ℂ) (observe a moved.1 moved.2.2)
  have hl : left u a i f.2 = sideL u a i f.2 := hSidesL u a i f.2 ha
  have hr : right u a i g.2 = sideR u a i g.2 := hSidesR u a i g.2 ha
  exact (congrArg₂ evaluation hl hr).symm

end

end QSampVerif.HNTest.NativeMeasurement

end


