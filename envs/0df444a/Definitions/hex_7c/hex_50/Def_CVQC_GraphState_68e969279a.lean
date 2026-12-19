-- Prove2me | Definitions.hex_7c.hex_50.Def_CVQC_GraphState_68e969279a
-- name    : CVQC_GraphState_68e969279a
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T07:25:10.720595+00:00
-- url     : https://prove2.me/theorems/7c500c5d-f315-54ad-a51c-f0e22933a8ee
-- title:
--   Pristine Ranked Sector Mean
-- statement:
--   - **Pristine Ranked Sector Mean.** Independent original pad and mask words can be averaged inside each canonical raw source record. The source setup and all source operator weights stay fixed while taking this average.
--   - **Pristine Replay On Seed.** A rejected original source score removes the complete physical branch, including every marked sector and later graph pad tape.
--   - **Graph Pauli Cell Average.** The actual Pauli readout of one original marked source cell averages exactly as its guarded analytic seed readout. Replay uses the authenticated representative table and the canonical inverse of the same long key, carrying the unused first replies independently.
--   - **Graph Pauli Recorded Output.** Every nonzero selected-pad reader is the literal cut of a source witness with that pad table and an accepted original graph record.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolNativePristineRankedSectorMean](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineRankedSectorMean.lean), [Lem_QSampVerif_ProtocolNativePristineReplayOnSeed](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineReplayOnSeed.lean), [Lem_QSampVerif_ProtocolNativeGraphPauliCellAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphPauliCellAverage.lean), [Lem_QSampVerif_ProtocolNativeGraphPauliRecordedOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphPauliRecordedOutput.lean), [Lem_QSampVerif_ProtocolNativeGraphPauliReferenceCell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphPauliReferenceCell.lean), [Lem_QSampVerif_ProtocolNativeGraphPauliSeedFactors](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphPauliSeedFactors.lean), [Lem_QSampVerif_ProtocolNativeGraphRecordedObserver](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphRecordedObserver.lean), [Lem_QSampVerif_ProtocolNativePristineAuthenticatedCell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineAuthenticatedCell.lean), [Lem_QSampVerif_ProtocolNativePristineAuthenticatedSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineAuthenticatedSchedule.lean), [Lem_QSampVerif_ProtocolNativePristineRecordedCell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineRecordedCell.lean), [Lem_QSampVerif_ProtocolNativePristineRecordedSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineRecordedSchedule.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphSourceBell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphSourceBell.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphSourceCoefficient](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphSourceCoefficient.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphCanonicalCoefficient](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphCanonicalCoefficient.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphSourceSpectator](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphSourceSpectator.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphSourceCell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphSourceCell.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineRankedSectorMean.lean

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

import Definitions.hex_7b.hex_8f.Def_CVQC_GraphState_b433f16e2a
import Definitions.hex_f6.hex_79.Def_CVQC_StatePreparation_b141ed48fe
import Definitions.hex_91.hex_3f.Def_CVQC_StatePreparation_0332ab8b40
import Definitions.hex_91.hex_a9.Def_CVQC_GraphState_7cacd7add2
import Definitions.hex_ba.hex_83.Def_CVQC_GraphState_c74891f816
import Definitions.hex_12.hex_d5.Def_CVQC_Protocol_4ddab61719
import Definitions.hex_cd.hex_c9.Def_CVQC_GraphState_6b04a4f783


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineRankedSectorMean


set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 12000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical

attribute [local irreducible] protocolNativePristineRankedMarkedSector
  protocolPreparationPublicSetup protocolPreparationGeometry protocolCoinPrecision protocolScale
  protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput TargetCircuit.encode

/-- Independent original pad and mask words can be averaged inside
each canonical raw source record. The source setup and all source
operator weights stay fixed while taking this average. -/
theorem nativeSourceCanonicalPristineLowReadout_meanReaders {S : QFHEScheme} {A B Y : Type*}
    [Fintype A] [Fintype B] [AddCommMonoid Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9) (anchor : Fin N → Fin 9)
    (t : ℝ) (T : Finset (Fin p.modes.length)) (f : ↥T → SourceDefectFamily)
    (read : A → B → NativeSourceCanonicalBranchReader (S := S) P p N Y) :
    let U := Fin N → NativeSourceSetupWithoutTags p.bits
    let val (u : U) (a : A) (b : B) := nativeSourceCanonicalPristineLowReadout P p N hK u cipher reference anchor t T f (read a b)
    let ca := (Fintype.card A : ℝ)⁻¹
    let cb := (Fintype.card B : ℝ)⁻¹
    let cu := (Fintype.card U : ℝ)⁻¹
    ca • (∑ a, cb • ∑ b, cu • ∑ u, val u a b) =
      cu • ∑ u, nativeSourceCanonicalPristineLowReadout P p N hK u cipher reference anchor t T f
        (fun pick marks hFull modes hMarked path hKeep s tags log ρ =>
          ca • ∑ a, cb • ∑ b, read a b pick marks hFull modes hMarked path hKeep s tags log ρ) := by
  intro U val ca cb cu
  let readAll : NativeSourceCanonicalBranchReader (S := S) P p N (A → B → Y) :=
    fun pick marks hFull modes hMarked path hKeep s tags log ρ a b =>
      read a b pick marks hFull modes hMarked path hKeep s tags log ρ
  let proj (a : A) (b : B) : (A → B → Y) →ₗ[ℝ] Y :=
    (LinearMap.proj b : (B → Y) →ₗ[ℝ] Y).comp (LinearMap.proj a : (A → B → Y) →ₗ[ℝ] (B → Y))
  let mean : (A → B → Y) →ₗ[ℝ] Y := ca • ∑ a, cb • ∑ b, proj a b
  let all (u : U) := nativeSourceCanonicalPristineLowReadout P p N hK u cipher reference anchor t T f readAll
  have hProjection (u : U) (a : A) (b : B) : all u a b = val u a b :=
    nativeSourceCanonicalPristineLowReadout_map P p N hK u cipher reference anchor t T f readAll (proj a b)
  have hMean (u : U) := nativeSourceCanonicalPristineLowReadout_map P p N hK u cipher reference anchor t T f readAll mean
  have hInner (u : U) : ca • (∑ a, cb • ∑ b, val u a b) =
      nativeSourceCanonicalPristineLowReadout P p N hK u cipher reference anchor t T f
        (fun pick marks hFull modes hMarked path hKeep s tags log ρ =>
          ca • ∑ a, cb • ∑ b, read a b pick marks hFull modes hMarked path hKeep s tags log ρ) := by
    have hHere := hMean u
    change mean (all u) = _ at hHere
    simpa only [mean,proj,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
      hProjection,readAll] using hHere
  suffices hSwap : ca • (∑ a, cb • ∑ b, cu • ∑ u, val u a b) =
      cu • ∑ u, ca • ∑ a, cb • ∑ b, val u a b by
    exact hSwap.trans (congrArg (cu • ·) (Finset.sum_congr rfl fun u _ => hInner u))
  simp only [← Finset.smul_sum,smul_smul]
  rw [show ca*(cb*cu) = cu*(ca*cb) by ring]
  apply congrArg ((cu*(ca*cb)) • ·)
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset B)) (t := (Finset.univ : Finset U))]
  exact Finset.sum_comm

/-- The original ranked marked sector uses a single canonical source
chart. The two raw graph tape means are taken inside the branch reader
with that roster held fixed. -/
theorem protocolNativePristineRankedMarkedSector_meanReaders
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (roster : PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C))
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (f : ↥T → SourceDefectFamily) (majority : Bool) (q : Fin (256*(8*protocolScale lam C.encode.length)) → Fin 4)
    (word : ↥T → Qubits 9) (neg : Bool) (o : Qubits width) :
    let m := mbqcVertexCount (protocolPreparationGeometry lam C)
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let slots := protocolPreparationCoinSlots lam C
    let Pad := Fin m → Qubits 4
    let Mask := Qubits m
    let after := List.ofFn (encodePreparationCoins slots bits roster.1 roster.2)
    let x := commonInput lam C
    let boundary := (offset x).length
    let tape := List.replicate boundary false++after
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
    let _ : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
    let hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
    let hs := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).1
    let hK := (congrArg (fun n : ℕ => n*n) hs).trans h.2.2.2.2.symm
    let marks := nativeSourceCastFamily hK T f
    let hSize : mbqcPlanVertices plans ≤ p.side*p.side := by
      have hVertices : mbqcPlanVertices plans = mbqcVertexCount (protocolPreparationGeometry lam C) :=
        congrArg mbqcVertexCount hGeo
      rw [← hs,hVertices]
      exact protocolPreparationPublic_fits lam C
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let U := Fin N → NativeSourceSetupWithoutTags p.bits
    let t : ℕ := 256*(8*protocolScale lam C.encode.length)
    let read (pad : Pad) (mask : Mask) :=
      let later := List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after
      let physical := protocolNativePristinePhysicalSourceBranch (S := S) front prior V P lam C p N plans hSize later
        (fun s => nativeOutputWord width (some s)) (fun i => if i = o then 1 else 0) t q
      nativeSourcePristineMarkedSectorBranch P p N h.2.2.2.2 marks.1 q physical majority (nativeSourceCastFamilyReply hK T f word) neg
    let average : NativeSourceCanonicalBranchReader (S := S) P p N ℂ :=
      fun pick vertices hFull modes hMarked path hKeep s tags log ρ =>
        (Fintype.card Pad : ℝ)⁻¹ • ∑ pad : Pad, (Fintype.card Mask : ℝ)⁻¹ • ∑ mask : Mask,
          read pad mask pick vertices hFull modes hMarked path hKeep s tags log ρ
    protocolNativePristineRankedMarkedSector S b front prior V suffix offset family lam C P reference width
      roster T f majority q word neg o =
    (Fintype.card U : ℂ)⁻¹ • ∑ u : U,
      nativeSourceCanonicalPristineLowReadout P p N h.2.2.2.2 u (fun _ => default) reference (fun _ => 0)
        t marks.1 marks.2 average := by
  intro m bits slots Pad Mask after x boundary tape plans p h inst hGeo hs hK marks hSize N U t read average
  let _ : NeZero p.side := inst
  rw [protocolNativePristineRankedMarkedSector_commonPlans hFront lam C P reference width roster T f majority q word neg o]
  unfold protocolNativePristineMarkedSectorForPlans
  let val (u : U) (pad : Pad) (mask : Mask) := nativeSourceCanonicalPristineLowReadout P p N h.2.2.2.2 u
    (fun _ => default) reference (fun _ => 0) (t : ℝ) marks.1 marks.2 (read pad mask)
  change (Fintype.card Pad : ℂ)⁻¹ • (∑ pad : Pad, (Fintype.card Mask : ℂ)⁻¹ • ∑ mask : Mask,
    (Fintype.card U : ℝ)⁻¹ • ∑ u : U, val u pad mask) = _
  have hMean := nativeSourceCanonicalPristineLowReadout_meanReaders P p N h.2.2.2.2
    (fun _ => default) reference (fun _ => 0) (t : ℝ) marks.1 marks.2 read
  change (Fintype.card Pad : ℝ)⁻¹ • (∑ pad : Pad, (Fintype.card Mask : ℝ)⁻¹ • ∑ mask : Mask,
    (Fintype.card U : ℝ)⁻¹ • ∑ u : U, val u pad mask) =
    (Fintype.card U : ℝ)⁻¹ • ∑ u : U,
      nativeSourceCanonicalPristineLowReadout P p N h.2.2.2.2 u (fun _ => default) reference (fun _ => 0)
        (t : ℝ) marks.1 marks.2 average at hMean
  simpa only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,smul_eq_mul] using hMean

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineReplayOnSeed


set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

private abbrev cvqcPrivate2_GraphRef (n r m : ℕ) := Qubits (r*r-m) × (Qubits n × (RSPTagVertex r × Fin 8 → Bool))
private abbrev cvqcPrivate2_RawArm (n r : ℕ) (I : Fin (r*r) → Type) :=
  (∀ i : Fin (r*r), Qubits 9 ⊕ (I i × Qubits 9)) ×
    ({j : Fin (nativeSourceWidth n (r*r)) // j ∉ Set.range (nativeSourceLiveCore n (r*r))} → Bool)

/-- A rejected original source score removes the complete physical
branch, including every marked sector and later graph pad tape. -/
theorem protocolNativePristinePhysicalSourceBranch_zero_of_score {S : QFHEScheme}
    {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (p : RSPPublicSetup) [NeZero p.side] (N : ℕ)
    (plans : List MBQCCopyPlan) (hFit : mbqcPlanVertices plans ≤ p.side*p.side)
    (later : Str) (decode : Str → Option O) (weight : O → ℝ) (t : ℕ) (q : Fin t → Fin 4)
    (pick : ℕ → Bool) (marks : Finset (RSPTagVertex p.side))
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side)
    (modes : Fin (rspSourceKeepWindows pick (p.side*p.side) N).before.length → Option SourceDefectFamily)
    (hMarked : ∀ i, (modes i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks)
    (path : NativeSourceLowFixedPath P S p.security p.depth (rspSourceKeepWindows pick (p.side*p.side) N) modes)
    (hKeep : p.side*p.side ≤ (path.log (p.side*p.side)).retained.length) (copied : Fin (p.side*p.side) → Bool)
    (tags : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel)
    (log : RSPAttemptLog) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hScore : rspAttemptChecks p.calibration p.defect p.modes.length log = false) :
    protocolNativePristinePhysicalSourceBranch front prior V P lam C p N plans hFit later decode weight t q
      pick marks hFull modes hMarked path hKeep copied tags log ρ = 0 := by
  unfold protocolNativePristinePhysicalSourceBranch
  dsimp only
  split
  · split
    · rw [hScore]
      rfl
    · rfl
  · rfl

/-- An admitted original source branch is read on the authenticated
representative of its own long graph seed. The two physical source
arms use the same witness, checked tags, and original graph observer. -/
theorem protocolNativePristinePhysicalSourceBranch_replayOnSeed {S : QFHEScheme}
    {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (p : RSPPublicSetup) [NeZero p.side] (N : ℕ)
    (plans : List MBQCCopyPlan) (hFit : mbqcPlanVertices plans ≤ p.side*p.side)
    (later : Str) (decode : Str → Option O) (t : ℕ) (q : Fin t → Fin 4) (o : O)
    (pick : ℕ → Bool) (marks : Finset (RSPTagVertex p.side))
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side)
    (modes : Fin (rspSourceKeepWindows pick (p.side*p.side) N).before.length → Option SourceDefectFamily)
    (hMarked : ∀ i, (modes i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks)
    (path : NativeSourceLowFixedPath P S p.security p.depth (rspSourceKeepWindows pick (p.side*p.side) N) modes)
    (hKeep : p.side*p.side ≤ (path.log (p.side*p.side)).retained.length) (copied : Fin (p.side*p.side) → Bool)
    (tags : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel)
    (representative : Str × Transcript) (repLog : RSPAttemptLog) :
    let x := commonInput lam C
    let r := p.side
    let windows := rspSourceKeepWindows pick (r*r) N
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let X := {path.orientationHistory (r := r) hFull hKeep input hInput false with copied := copied}
    let right (i : Fin (r*r)) := (path.retained (Fin.cast hFull.symm i) true).marked
    let trailing := cast (congrArg (fun k => Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ)
      hFull) path.trailing.2
    let majority := nativeSourceMajority r marks (X.orientation marks)
    let log := (path.log (r*r)).withCheckedTags r marks tags
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S p.security p.depth (nativeOriginalRetainedStep P windows false i.val)
    let m := mbqcPlanVertices plans
    let R := cvqcPrivate2_GraphRef P.n r m
    let A := cvqcPrivate2_RawArm P.n r I
    let E := mbqcOriginalRosterInputEquiv plans R
    let graph (P' : Prover) (w : Str × Transcript) (l : RSPAttemptLog) (ψ : Qubits m → ℂ) (η : R → ℂ)
        (left right : A → Matrix (Qubits P'.n) (MBQCOriginalRosterBasis plans R 0) ℂ) :=
      protocolNativeGraphSourcePauliSeedReadout front prior V P' lam C (2*N) bits r decode o plans w l E ψ η left right
    ∀ (hSmall : tagMinority marks (X.orientation marks) ≤ t),
      rspAttemptChecks p.calibration p.defect p.modes.length log = true →
      (∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w) →
      (∀ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w → ∀ P' ψ η left right,
        graph P' w log ψ η left right = graph P' representative repLog ψ η left right) →
      protocolNativePristinePhysicalSourceBranch front prior V P lam C p N plans hFit later decode
        (fun i => if i = o then 1 else 0) t q pick marks hFull modes hMarked path hKeep copied tags log
        (NativeSourceLowFixedPath.canonicalOrientationDensity path hFull hKeep marks copied tags) =
      protocolNativeGraphSourcePauliOnSeed front prior V P lam C (2*N) bits decode o plans hFit X marks tags right trailing
        hSmall (zeroState P.n) majority q representative repLog := by
  intro x r windows bits input hInput X right trailing majority log I m R A E graph hSmall hScore hExists hRead
  apply protocolNativePristinePhysicalSourceBranch_replay front prior V P lam C p N plans hFit later decode t q o
    pick marks hFull modes hMarked path hKeep copied tags log _ hSmall hScore hExists
  intro w h
  exact protocolNativeGraphSourcePhysicalPauliReadout_representative front prior V P lam C w.1 (2*N) bits w.2
    decode o plans hFit X marks tags right trailing hSmall (zeroState P.n) majority q representative repLog (hRead w h)

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphPauliCellAverage


set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 15600
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel Distillation MBQCPadWord
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolNativeGraphSourcePhysicalPauliReadout
  protocolNativeGraphSourcePauliOnSeed protocolNativeGraphSourcePauliSeedReadout

private abbrev cvqcPrivate3_Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev cvqcPrivate3_Seed (m : ℕ) := (Fin m → Key) × Qubits m
private abbrev cvqcPrivate3_Density (n j : ℕ) := Matrix (Qubits (nativeSourceWidth n j)) (Qubits (nativeSourceWidth n j)) ℂ
private abbrev cvqcPrivate3_GraphRef (n r m : ℕ) := Qubits (r*r-m) × (Qubits n × (RSPTagVertex r × Fin 8 → Bool))
private abbrev cvqcPrivate3_RawArm (n r : ℕ) (I : Fin (r*r) → Type) :=
  (∀ i : Fin (r*r), Qubits 9 ⊕ (I i × Qubits 9)) ×
    ({j : Fin (nativeSourceWidth n (r*r)) // j ∉ Set.range (nativeSourceLiveCore n (r*r))} → Bool)

/-- The actual Pauli readout of one original marked source cell
averages exactly as its guarded analytic seed readout. Replay uses the
authenticated representative table and the canonical inverse of the
same long key, carrying the unused first replies independently. -/
theorem protocolNativeGraphSourcePhysicalPauliReadout_cellAverage {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {κ L bits N r t : ℕ} [NeZero r]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (stop sourceBits : ℕ)
    (decode : Str → Option O) (o : O) (plans : List MBQCCopyPlan)
    (calibration defect : ℕ) (modes : List RSPComputationMode) (hModes : modes.length = r*r)
    (K : ℕ) (hKMode : K = modes.length)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (marks : Finset (RSPTagVertex r))
    (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (copied : Fin (r*r) → Bool) (ψ₀ : QState P.n) (conjugate : Bool) (q : Fin t → Fin 4)
    (rwitness : cvqcPrivate3_Seed (mbqcPlanVertices plans) → Str × Transcript) (rl : cvqcPrivate3_Seed (mbqcPlanVertices plans) → RSPAttemptLog) :
    let m := mbqcPlanVertices plans
    let pick := rspIndexedChoice calibration modes.length defect coins
    let windows := rspSourceKeepWindows pick K N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S κ L windows family) (hSlot : m ≤ windows.before.length)
      (hFull : windows.before.length = r*r),
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    (∀ j : Fin (r*r), j ∈ D ↔ (family (Fin.cast hFull.symm j)).isSome = true) →
    path.request = rspIndexedRequest calibration defect modes coins →
    let hSize := hSlot.trans hFull.le
    let hFit : m ≤ (rspKeptIndices pick K N).length :=
      hSlot.trans (by rw [← (rspSourceKeepWindows_spec pick K N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick K N m hFit
    let mode (j : Fin m) := decide (modes.getD j.val .computational = .computational)
    let addr := nativeSourceGraphPrefixAddresses hSize
    let marked := Finset.univ.filter (fun i : Fin m => addr (.inl i) ∈ marks)
    let Comp := NativeSourcePristineSite r marks → Bool
    let Unused := {j : Fin (r*r-m) // addr (.inr j) ∉ marks} → Bool
    let AxisBook := Fin m → Qubits 2
    let Pad := Fin m → Qubits 4
    let Mask := Qubits m
    let F := nativeSourceOriginalGraphPristineAnswerEquiv hSize marks
    let G := nativeSourceComputationKeyTableRegroup mode
    let word (j : ↥marked) := nativeSourceLowActiveKeptLabel (family (j.val.castLE hSlot))
      (path.raw (j.val.castLE hSlot)).2 0
    let active (comp : Comp) (j : {i : Fin m // i ∉ marked}) :=
      (F comp).1 ⟨j.val,by simpa only [marked,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let ticket (axis : AxisBook) (comp : Comp) (pad : Pad) (j : Fin m) :=
      ((axis j,nativeSourceComputationMarkedAnswers marked word (active comp) j),pad j)
    let unused (u : Unused) (i : Fin windows.before.length) :=
      nativeSourceGraphUnusedReply hSize marks u ((rspTagVertexOrder r).symm (Fin.cast hFull i))
    let request (c : Fin m → cvqcPrivate3_Ticket) := rspIndexedRequest calibration defect modes (originalGraphReticketCoins site c coins)
    let answer (c : Fin m → cvqcPrivate3_Ticket) (u : Unused) (i : Fin windows.before.length) :=
      if hi : i.val < m then (c ⟨i.val,hi⟩).1.2 else unused u i
    let refill (c : Fin m → cvqcPrivate3_Ticket) (u : Unused) := path.withFreshLabels (request c) (path.computationReplies (answer c u))
    let hKeep : ∀ c u, r*r ≤ ((refill c u).log (r*r)).retained.length := by
      intro c u
      have h := path.graphTickets_retained_length (N := N) P calibration defect modes coins K hKMode hSlot c
        (path.computationReplies (answer c u))
      change ((refill c u).log K).retained.length = windows.before.length at h
      have hLength := congrArg (fun k => ((refill c u).log k).retained.length) (hKMode.trans hModes).symm
      exact ((hLength.trans h).trans hFull).ge
    ∀ (hSmall : tagMinority marks (nativeSourceCopiedOrientation marks copied) ≤ t)
      (actual : AxisBook → Comp → Pad → Mask → Str × Transcript),
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let Index (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    let X (c : Fin m → cvqcPrivate3_Ticket) (u : Unused) : NativeSourceOrientationHistory S κ L P.n r Index :=
      {(refill c u).orientationHistory hFull (hKeep c u) input hInput false with copied := copied}
    let other (c : Fin m → cvqcPrivate3_Ticket) (u : Unused) (i : Fin (r*r)) :=
      ((refill c u).retained (Fin.cast hFull.symm i) true).marked
    let tail (c : Fin m → cvqcPrivate3_Ticket) (u : Unused) := cast (congrArg (cvqcPrivate3_Density P.n) hFull) (refill c u).trailing.2
    let R := cvqcPrivate3_GraphRef P.n r m
    let A := cvqcPrivate3_RawArm P.n r Index
    let E := mbqcOriginalRosterInputEquiv plans R
    let graph (P' : Prover) (w : Str × Transcript) (l : RSPAttemptLog) (ψ : Qubits m → ℂ) (η : R → ℂ)
        (left right : A → Matrix (Qubits P'.n) (MBQCOriginalRosterBasis plans R 0) ℂ) :=
      protocolNativeGraphSourcePauliSeedReadout front prior V P' lam C stop sourceBits r decode o plans w l E ψ η left right
    (∀ axis comp pad mask,
      let c := ticket axis comp pad
      let u := (F comp).2
      let seed : cvqcPrivate3_Seed m := ((G c).1,mask)
      let log := (X c u).log.withCheckedTags r marks tags
      ∀ P' ψ η left right, graph P' (actual axis comp pad mask) log ψ η left right =
        graph P' (rwitness seed) (rl seed) ψ η left right) →
    let physical (axis : AxisBook) (comp : Comp) (pad : Pad) (mask : Mask) :=
      let c := ticket axis comp pad
      let u := (F comp).2
      let w := actual axis comp pad mask
      protocolNativeGraphSourcePhysicalPauliReadout front prior V P lam C w.1 stop sourceBits w.2 decode o plans hSize
        (X c u) marks tags (other c u) (tail c u) hSmall ψ₀ conjugate q
    let read (seed : cvqcPrivate3_Seed m) (u : Unused) :=
      let c := originalRSPGraphSeedTickets mode seed.1
      protocolNativeGraphSourcePauliOnSeed front prior V P lam C stop sourceBits decode o plans hSize
        (X c u) marks tags (other c u) (tail c u) hSmall ψ₀ conjugate q (rwitness seed) (rl seed)
    (Fintype.card AxisBook : ℂ)⁻¹ • ∑ axis : AxisBook, ∑ comp : Comp,
      (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, (Fintype.card Mask : ℂ)⁻¹ • ∑ mask : Mask, physical axis comp pad mask =
      ((Fintype.card Comp : ℂ)*(2 : ℂ)^marked.card) • ((Fintype.card Unused : ℂ)⁻¹ • ∑ u : Unused,
        (Fintype.card (cvqcPrivate3_Seed m) : ℂ)⁻¹ • ∑ seed : cvqcPrivate3_Seed m,
          if (fun j : ↥marked => (nativeSourceComputationKeyAxisReply (mode j.val) (seed.1 j.val)).2) = word then
            read seed u else 0) := by
  subst K
  intro m pick windows family path hSlot hFull D hMarked hRequest hSize hFit site mode addr marked Comp Unused
    AxisBook Pad Mask F G word active ticket unused request answer refill hKeep hSmall actual
    input hInput Index X other tail R A E graph hReplay physical read
  have hPhysical (axis : AxisBook) (comp : Comp) (pad : Pad) (mask : Mask) :
      physical axis comp pad mask = read ((G (ticket axis comp pad)).1,mask) (F comp).2 := by
    let c := ticket axis comp pad
    let u := (F comp).2
    let seed : cvqcPrivate3_Seed m := ((G c).1,mask)
    let w := actual axis comp pad mask
    have hCell := hReplay axis comp pad mask
    have hRep := protocolNativeGraphSourcePhysicalPauliReadout_representative front prior V P lam C w.1 stop sourceBits w.2
      decode o plans hSize (X c u) marks tags (other c u) (tail c u) hSmall ψ₀ conjugate q (rwitness seed) (rl seed) hCell
    have hInverse := protocolNativeGraphSourcePauliOnSeed_ticketInverse front prior V P lam C stop decode o plans
      calibration defect modes hModes coins marks tags copied ψ₀ conjugate q (rwitness seed) (rl seed) sourceBits
      path hSlot hFull hMarked hRequest c (unused u) (fun k => hKeep k u) hSmall
    exact hRep.trans hInverse
  simp only [hPhysical]
  exact nativeSourceOriginalGraphComputation_seedMaskAverage hSize marks mode word read

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphPauliRecordedOutput


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open RSPMBQCSharedReplay Distillation MBQCPadWord
open scoped Classical Matrix

attribute [local irreducible] commonInput protocolNativeTargetCutOutput NativeFixedTranscript.Path
  originalGraphSeedHistory mbqcOriginalRosterSeedTerminalPads validateCopies

private abbrev cvqcPrivate4_Seed (p : List MBQCCopyPlan) := (Fin (mbqcPlanVertices p) → Key) × Qubits (mbqcPlanVertices p)
private abbrev cvqcPrivate4_Density (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ
private abbrev cvqcPrivate4_Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev cvqcPrivate4_Inputs (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i
private abbrev cvqcPrivate4_SelectedRead (A : Type*) (P : Prover) (O : Type*) :=
  (A → ZMod 2 × ZMod 2) → cvqcPrivate4_Density P →ₗ[ℂ] (O → ℂ)

/-- Every nonzero selected-pad reader is the literal cut of a source
witness with that pad table and an accepted original graph record. -/
def protocolNativeGraphOriginalRecordedObserverSupported {A O Ref : Type*}
    [Fintype O] [DecidableEq O] [Fintype Ref] [DecidableEq Ref]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (stop r : ℕ) [NeZero r] (decode : Str → Option O) (plans : List MBQCCopyPlan)
    (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (w : cvqcPrivate4_Seed plans → Str × Transcript) (priorLog : RSPAttemptLog)
    (selected : A ↪ (Σ i : Fin plans.length, Fin plans[i].shape.rows))
    (observe : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds plans) →
      Path P (stop+1+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum → cvqcPrivate4_SelectedRead A P O) : Prop :=
  let x := commonInput lam C
  let msg := (rspVerifierTagMessage r priorLog).take (V.msgBound x)
  let start := stop+1
  ∀ a edge terminal table,
    observe a edge terminal table = 0 ∨ ∃ s : cvqcPrivate4_Seed plans,
      let history := (w s).2++[(msg,reply P.steps[stop]? a)]++
        originalGraphSeedHistory P plans front x start edge terminal (List.ofFn s.1) (List.ofFn s.2)
      (front.output (front.view x (w s).1 history)).isSome = true ∧
      mbqcOriginalRosterSeedTerminalPads P plans Ref front x start hCols edge s ∘ selected = table ∧
      observe a edge terminal table =
        protocolNativeTargetCutOutput front prior V P lam C (w s).1 (front.rounds x) history decode

/-- Every genuine accepted seed of a passing original raw row is
represented at its exact selected pad, with the original continuation. -/
def protocolNativeGraphOriginalRecordedObserverRepresents {A O Ref : Type*}
    [Fintype O] [DecidableEq O] [Fintype Ref] [DecidableEq Ref]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (stop r : ℕ) [NeZero r] (decode : Str → Option O) (plans : List MBQCCopyPlan)
    (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (w : cvqcPrivate4_Seed plans → Str × Transcript) (priorLog : RSPAttemptLog)
    (selected : A ↪ (Σ i : Fin plans.length, Fin plans[i].shape.rows))
    (observe : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds plans) →
      Path P (stop+1+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum → cvqcPrivate4_SelectedRead A P O) : Prop :=
  let x := commonInput lam C
  let cap := V.msgBound x
  let msg := (rspVerifierTagMessage r priorLog).take cap
  let start := stop+1
  ∀ a edge terminal, rspTagReplyAccepted r priorLog ((reply P.steps[stop]? a).take cap) = true →
    ∀ s : cvqcPrivate4_Seed plans,
      let tail := originalGraphSeedHistory P plans front x start edge terminal (List.ofFn s.1) (List.ofFn s.2)
      let history := (w s).2++[(msg,reply P.steps[stop]? a)]++tail
      validateCopies plans 0 (List.ofFn s.1) (List.ofFn s.2) front x tail = true →
        observe a edge terminal (mbqcOriginalRosterSeedTerminalPads P plans Ref front x start hCols edge s ∘ selected) =
          protocolNativeTargetCutOutput front prior V P lam C (w s).1 (front.rounds x) history decode

/-- The same tape witness makes each recorded reader a positive,
trace-bounded observer for both arms of the graph output. -/
theorem protocolNativeGraphOriginalRecordedObserverSupported.toSelectedGraphObserver {A O Ref : Type*}
    [Fintype O] [DecidableEq O] [Fintype Ref] [DecidableEq Ref]
    {front prior V : ClassicalVerifier} {P : Prover} {lam : ℕ} {C : TargetCircuit}
    {stop r : ℕ} [NeZero r] {decode : Str → Option O} {plans : List MBQCCopyPlan}
    {hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns}
    {w : cvqcPrivate4_Seed plans → Str × Transcript} {priorLog : RSPAttemptLog}
    {selected : A ↪ (Σ i : Fin plans.length, Fin plans[i].shape.rows)}
    {observe : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds plans) →
      Path P (stop+1+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum → cvqcPrivate4_SelectedRead A P O}
    (h : protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref) front prior V P lam C stop r decode
      plans hCols w priorLog selected observe) (a) (edge) (terminal) :
    ProtocolNativeSelectedGraphObserver front prior V P lam C decode (observe a edge terminal) := by
  intro table
  rcases h a edge terminal table with hz | ⟨seed,_,_,hRead⟩
  · exact Or.inl hz
  · exact Or.inr ⟨(w seed).1,_,hRead⟩

/-- A single authenticated family of selected-pad readers suffices for
all guarded physical Pauli coefficients and all spectator columns. -/
theorem protocolNativeGraphSourcePauliSeedReadout_originalRecords {A O Ref : Type*}
    [Fintype A] [Fintype O] [DecidableEq O] [Fintype Ref] [DecidableEq Ref]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (stop bits r : ℕ) [NeZero r] (decode : Str → Option O) (plans : List MBQCCopyPlan)
    (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (w : cvqcPrivate4_Seed plans → Str × Transcript) (log : cvqcPrivate4_Seed plans → RSPAttemptLog) (priorLog : RSPAttemptLog)
    (selected : A ↪ (Σ i : Fin plans.length, Fin plans[i].shape.rows))
    (hSeed : ∀ s, originalRSPGraphSeed plans (log s) (w s).1 bits = s)
    (hMessage : ∀ s, rspVerifierTagMessage r (log s) = rspVerifierTagMessage r priorLog)
    (hBell : ∀ s raw, rspTagReplyAccepted r (log s) raw = rspTagReplyAccepted r priorLog raw) :
    let x := commonInput lam C
    let cap := V.msgBound x
    let bell := P.steps[stop]?
    let msg := (rspVerifierTagMessage r priorLog).take cap
    let start := stop+1
    let e := mbqcPlanEdgeRounds plans
    let Row := Path P start e
    let End := Path P (start+e) (mbqcOriginalTerminalSizes plans).sum
    let passed (a : Outcome bell) := rspTagReplyAccepted r priorLog ((reply bell a).take cap) = true
    let tail (edge : Row) (terminal : End) (s : cvqcPrivate4_Seed plans) :=
      originalGraphSeedHistory P plans front x start edge terminal (List.ofFn s.1) (List.ofFn s.2)
    let history (a : Outcome bell) (edge : Row) (terminal : End) (s : cvqcPrivate4_Seed plans) :=
      (w s).2++[(msg,reply bell a)]++tail edge terminal s
    let pad (edge : Row) (s : cvqcPrivate4_Seed plans) : A → ZMod 2 × ZMod 2 :=
      mbqcOriginalRosterSeedTerminalPads P plans Ref front x start hCols edge s ∘ selected
    let read (a : Outcome bell) (edge : Row) (terminal : End) (s : cvqcPrivate4_Seed plans) :=
      protocolNativeTargetCutOutput front prior V P lam C (w s).1 (front.rounds x) (history a edge terminal s) decode
    let supported (a : Outcome bell) (edge : Row) (terminal : End) (obs : cvqcPrivate4_SelectedRead A P O) :=
      ∀ table, obs table = 0 ∨ ∃ s : cvqcPrivate4_Seed plans,
        (front.output (front.view x (w s).1 (history a edge terminal s))).isSome = true ∧
          pad edge s = table ∧ obs table = read a edge terminal s
    let represents (a : Outcome bell) (edge : Row) (terminal : End) (obs : cvqcPrivate4_SelectedRead A P O) :=
      ∀ s : cvqcPrivate4_Seed plans, validateCopies plans 0 (List.ofFn s.1) (List.ofFn s.2) front x (tail edge terminal s) = true →
        obs (pad edge s) = read a edge terminal s
    (∀ a edge terminal, passed a → ∃ obs, supported a edge terminal obs ∧ represents a edge terminal obs) →
    ∃ observe : Outcome bell → Row → End → cvqcPrivate4_SelectedRead A P O,
      protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref) front prior V P lam C stop r decode
        plans hCols w priorLog selected observe ∧
      protocolNativeGraphOriginalRecordedObserverRepresents (Ref := Ref) front prior V P lam C stop r decode
        plans hCols w priorLog selected observe ∧
      ∀ {B I : Type*} [Fintype I] {e₁ z₁ e₂ z₂ : ℕ}
        (E : MBQCOriginalRosterBasis plans Ref 0 ≃ B × Ref) (ψ : B → ℂ) (η : Ref → ℂ)
        (equator₁ : Fin e₁ ↪ cvqcPrivate4_Inputs plans) (comp₁ : Fin z₁ ↪ cvqcPrivate4_Inputs plans)
        (equator₂ : Fin e₂ ↪ cvqcPrivate4_Inputs plans) (comp₂ : Fin z₂ ↪ cvqcPrivate4_Inputs plans)
        (K : cvqcPrivate4_Labels e₁ z₁ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans Ref 0) ℂ)
        (L : cvqcPrivate4_Labels e₂ z₂ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans Ref 0) ℂ)
        (allow : cvqcPrivate4_Seed plans → Prop) (allowL : cvqcPrivate4_Labels e₁ z₁ → Prop) (allowR : cvqcPrivate4_Labels e₂ z₂ → Prop),
        let book (s : cvqcPrivate4_Seed plans) := (mbqcOriginalRosterInputKeysEquiv plans).symm s.1
        let descriptionsL (s : cvqcPrivate4_Seed plans) := mbqcOriginalRosterSourceDescriptions equator₁ comp₁ (book s)
        let descriptionsR (s : cvqcPrivate4_Seed plans) := mbqcOriginalRosterSourceDescriptions equator₂ comp₂ (book s)
        (∀ s, allowL (descriptionsL s) ↔ allow s) → (∀ s, allowR (descriptionsR s) ↔ allow s) →
        (Fintype.card (cvqcPrivate4_Seed plans) : ℂ)⁻¹ • (∑ s : cvqcPrivate4_Seed plans, if allow s then
          fun o => protocolNativeGraphSourcePauliSeedReadout front prior V P lam C stop bits r decode o plans
            (w s) (log s) E ψ η (K (descriptionsL s)) (L (descriptionsR s)) else 0) =
        protocolNativeGraphOriginalRecordedOutput front P x stop cap r plans hCols priorLog E ψ ψ
          (Matrix.replicateCol Unit η) (1 : Matrix Ref Ref ℂ) equator₁ comp₁ equator₂ comp₂ K L selected allowL allowR observe := by
  intro x cap bell msg start e Row End passed tail history pad read supported represents hRaw
  let observe (a : Outcome bell) (edge : Row) (terminal : End) : cvqcPrivate4_SelectedRead A P O :=
    if h : passed a then (hRaw a edge terminal h).choose else 0
  have hSupported (a : Outcome bell) (edge : Row) (terminal : End) : supported a edge terminal (observe a edge terminal) := by
    by_cases h : passed a
    · unfold observe
      rw [dif_pos h]
      exact (hRaw a edge terminal h).choose_spec.1
    · unfold observe
      rw [dif_neg h]
      intro table
      left
      rfl
  have hRepresents (a : Outcome bell) (edge : Row) (terminal : End) (h : passed a) :
      represents a edge terminal (observe a edge terminal) := by
    unfold observe
    rw [dif_pos h]
    exact (hRaw a edge terminal h).choose_spec.2
  refine ⟨observe,hSupported,hRepresents,?_⟩
  intro B I hI e₁ z₁ e₂ z₂ E ψ η equator₁ comp₁ equator₂ comp₂ K L allow allowL allowR book descriptionsL descriptionsR hL hR
  unfold protocolNativeGraphSourcePauliSeedReadout
  exact protocolNativeGraphSourceBellReadout_recordedMean front prior V P lam C stop bits r decode plans hCols
    w log priorLog E ψ ψ (Matrix.replicateCol Unit η) (1 : Matrix Ref Ref ℂ) equator₁ comp₁ equator₂ comp₂ K L selected
    allow allowL allowR observe hSeed hMessage hBell hL hR hRepresents

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphPauliReferenceCell


set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 13700
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

attribute [local irreducible] protocolNativeGraphSourceBellReadout protocolRosterPlansFromTape
  protocolPreparationFrontSetup commonInput

private abbrev cvqcPrivate5_Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev cvqcPrivate5_Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × Qubits (mbqcPlanVertices plans)

/-- The actual original raw source cell supplies the representative
table used by the Pauli source readout. Every matched ticket uses an
authenticated source transcript and the representative of its own
long graph key and sweep mask. -/
theorem protocolNativeGraphSourcePauliSeedReadout_referenceCell {O R B I : Type*}
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype I]
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config source geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hCap : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (P₀ : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O) (referenceTape : Str) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let cap := V.msgBound x
    let after := referenceTape.drop boundary
    let read (P : Prover) (w : Str × Transcript) (log : RSPAttemptLog) (o : O)
        (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ : B → ℂ) (η : R → ℂ)
        (F G : I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ) :=
      protocolNativeGraphSourcePauliSeedReadout front prior V P lam C (2*N) bits p.side decode o plans w log E ψ η F G
    ∀ (_A : RSPPreparedSourceAdvice S p.security p.depth cap) (_hCode : p.evalCode = sourceCircuit.code)
      {packetSize data gates reports : ℕ} (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap →
    ∀ (marks : Finset (RSPTagVertex p.side)) (tags : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel)
      (setup : Fin N → RSPAttemptSetupCoins p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth),
    let coins := rspSourceSectionCoins setup cipher
    let pick := rspIndexedChoice p.calibration K p.defect coins
    ∀ (clock : ℕ), clock = K →
    let windows := rspSourceKeepWindows pick clock N
    ∀ {defects : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P₀ S p.security p.depth windows defects)
      (hSlots : m ≤ windows.before.length) (_hFull : windows.before.length = p.side*p.side),
    let hFit : m ≤ (rspKeptIndices pick clock N).length :=
      hSlots.trans (by rw [← (rspSourceKeepWindows_spec pick clock N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick clock N m hFit
    let mode (j : Fin m) := decide (p.modes.getD j.val .computational = .computational)
    let priorLog := (path.log K).withCheckedTags p.side marks tags
    path.request = rspIndexedRequest p.calibration p.defect p.modes coins →
    path.decode = sourceFirstDecoder p.evalCode → rspAttemptChecks p.calibration p.defect K (path.log K) = true →
    ∃ (rl : cvqcPrivate5_Seed plans → RSPAttemptLog) (rwitness : cvqcPrivate5_Seed plans → Str × Transcript),
      (∀ seed, ProtocolSourceLogRealized S p cap ((rwitness seed).1.drop bits) (rl seed) (rwitness seed) ∧
        (rwitness seed).1.drop boundary = after ∧
        protocolRosterPlansFromTape lam C boundary (rwitness seed).1 = plans ∧
        originalRSPGraphSeed plans (rl seed) (rwitness seed).1 bits = seed ∧
        K ≤ (rl seed).retained.length ∧ rspAttemptChecks p.calibration p.defect K (rl seed) = true ∧
        rspVerifierTagMessage p.side (rl seed) = rspVerifierTagMessage p.side priorLog ∧
        ∀ raw, rspTagReplyAccepted p.side (rl seed) raw = rspTagReplyAccepted p.side priorLog raw) ∧
      ∀ (tickets : Fin m → cvqcPrivate5_Ticket) (unused : Fin windows.before.length → Bool) (mask : Qubits m),
      let request := rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site tickets coins)
      let answer (i : Fin windows.before.length) := if hi : i.val < m then (tickets ⟨i.val,hi⟩).1.2 else unused i
      let path' := path.withFreshLabels request (path.computationReplies answer)
      let log := (path'.log K).withCheckedTags p.side marks tags
      let later := List.ofFn (originalRSPGraphSeedWord (fun j => (tickets j).2))++List.ofFn mask++after
      let seed := ((nativeSourceComputationKeyTableRegroup mode tickets).1,mask)
      (∀ j : Fin m, let i := j.castLE hSlots; (defects i).isSome = true →
        nativeSourceLowActiveKeptLabel (defects i) (path.raw i).2 0 = (tickets j).1.2) →
      rspAttemptChecks p.calibration p.defect K log = true ∧
      (∃ actual, ProtocolSourceLogRealized S p cap later log actual) ∧
      ∀ actual, ProtocolSourceLogRealized S p cap later log actual →
      ∀ (P : Prover) (o : O) (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ : B → ℂ) (η : R → ℂ)
        (F G : I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ),
      read P actual log o E ψ η F G = read P (rwitness seed) (rl seed) o E ψ η F G := by
  intro x boundary plans p inst K N bits m cap after read A hCode packetSize data gates reports hPackets hReport hNine
    marks tags setupCoins cipher coins pick clock hClock
  subst clock
  intro windows defects path hSlots hFull hFit site mode priorLog hRequest hDecode hScore
  let _ : NeZero p.side := inst
  have hReference := protocolNativeGraphSourceBellReadout_referenceCell
    (O := O) (R := R) (B := B) (I := I) (T := Unit) hFront hAuth hLayout hRun hFour hCCZ hTarget hMsg hCap hClocks
    hNextFront hNextPrior hAcceptPrior P₀ lam C decode referenceTape
  have hSource := hReference A hCode hPackets hReport hNine
  have hRaw := hSource marks tags setupCoins cipher (defects := defects)
  have hPath := hRaw path
  have hSlotsFull := hPath hSlots hFull
  have hRequestFull := hSlotsFull hRequest
  have hDecodedFull := hRequestFull hDecode
  have hPassed := hDecodedFull hScore
  obtain ⟨rl,rwitness,hFamily,hCell⟩ := hPassed
  refine ⟨rl,rwitness,hFamily,?_⟩
  intro tickets unused mask request answer path' log later seed hCompatible
  have hAt := hCell tickets unused mask
  have hMatch := hAt hCompatible
  obtain ⟨hExists,hSame⟩ := hMatch
  let hMode := (protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.2
  have hGuard := (path.graphTickets_cell P₀ p.calibration p.defect p.modes hMode coins plans marks tags
    hSlots hFull tickets unused hRequest).1.1
  let score (k : ℕ) (u : NativeSourceLowFixedPath P₀ S p.security p.depth windows defects) :=
    rspAttemptChecks p.calibration p.defect k ((u.log k).withCheckedTags p.side marks tags)
  change score (p.side*p.side) path' = score (p.side*p.side) path at hGuard
  have hPriorScore : score K path = true := by
    unfold score
    rw [RSPAttemptLog.withCheckedTags_score]
    exact hScore
  refine ⟨?_,hExists,?_⟩
  · change score K path' = true
    have hKMode : K = p.side*p.side := hMode
    rw [hKMode] at hPriorScore ⊢
    exact hGuard.trans hPriorScore
  intro actual hActual P o E ψ η F G
  have h := hSame actual hActual P o E ψ ψ (Matrix.replicateCol Unit η) (1 : Matrix R R ℂ) F G
  unfold read protocolNativeGraphSourcePauliSeedReadout
  have hSeedRep : originalRSPGraphSeed plans (rl seed) (rwitness seed).1 bits = seed := (hFamily seed).2.2.2.1
  rw [hSeedRep]
  exact h

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphPauliSeedFactors


set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 15800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel MBQCPadWord Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

private abbrev cvqcPrivate6_Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev cvqcPrivate6_Workspace (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev cvqcPrivate6_Density (n k : ℕ) := Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ

/-- The marked chronological slots in the original graph agree with
the marked sites of the full physical source prefix. -/
theorem nativeSourceGraphActiveMarked_eq (plans : List MBQCCopyPlan) {r : ℕ} [NeZero r]
    (hSize : mbqcPlanVertices plans ≤ r*r) (marks : Finset (RSPTagVertex r)) :
    mbqcOriginalActiveMarkedSlots plans hSize (marks.map (rspTagVertexOrder r).toEmbedding) =
      Finset.univ.filter (fun i : Fin (mbqcPlanVertices plans) => nativeSourceGraphPrefixAddresses hSize (.inl i) ∈ marks) := by
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact mbqcOriginalActiveMarkedSlots_source plans hSize marks i

/-- At one original raw source cell with fixed unused pristine bits,
the authenticated seed readout uses two guarded Fourier coefficients,
the prescribed clear graph input, and the original completed spectator.
Each coefficient also has the same normalized physical first-axis
reference needed by the positive bound. -/
theorem protocolNativeGraphSourcePauliOnSeed_physicalFactors {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {κ L bits N r t : ℕ} [NeZero r]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (stop sourceBits : ℕ)
    (decode : Str → Option O) (plans : List MBQCCopyPlan)
    (calibration defect : ℕ) (modes : List RSPComputationMode) (hModes : modes.length = r*r)
    (coins : ℕ → RSPAttemptCoins S κ L bits)
    (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (copied : Fin (r*r) → Bool) (ψ₀ : QState P.n) (conjugate : Bool) (q : Fin t → Fin 4) :
    let m := mbqcPlanVertices plans
    let pick := rspIndexedChoice calibration modes.length defect coins
    let windows := rspSourceKeepWindows pick (r*r) N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S κ L windows family) (hSlot : m ≤ windows.before.length)
      (hFull : windows.before.length = r*r),
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    (∀ j : Fin (r*r), j ∈ D ↔ (family (Fin.cast hFull.symm j)).isSome = true) →
    path.request = rspIndexedRequest calibration defect modes coins →
    let hSize : m ≤ r*r := hSlot.trans hFull.le
    let hFit : m ≤ (rspKeptIndices pick (r*r) N).length :=
      hSlot.trans (by rw [← (rspSourceKeepWindows_spec pick (r*r) N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick (r*r) N m hFit
    let mode (j : Fin m) := decide (modes.getD j.val .computational = .computational)
    let marked := mbqcOriginalActiveMarkedSlots plans hSize D
    let equator := marked.filter fun j => mode j = false
    let comp := marked.filter fun j => mode j = true
    let Letters := (Fin equator.card → ZMod 8) × (Fin comp.card → ZMod 2)
    let describe := mbqcOriginalRosterSourceDescriptions (mbqcOriginalGraphMarkedEmbedding plans equator)
      (mbqcOriginalGraphMarkedEmbedding plans comp)
    let addr := nativeSourceGraphPrefixAddresses hSize
    ∀ (word : ↥marked → Bool),
    let Unused := {j : Fin (r*r-m) // addr (.inr j) ∉ marks} → Bool
    let guard (key : Fin m → Key) := (fun j : ↥marked => (nativeSourceComputationKeyAxisReply (mode j.val) (key j.val)).2) = word
    let order := nativeSourcePristineRetainedOrder pick hFull
    let ticket (key : Fin m → Key) := originalRSPGraphSeedTickets mode key
    let answer (key : Fin m → Key) (unused : Unused) (i : Fin windows.before.length) :=
      if hi : i.val < m then (ticket key ⟨i.val,hi⟩).1.2 else nativeSourceGraphUnusedReply hSize marks unused (order.symm i)
    let label (key : Fin m → Key) (unused : Unused) : ∀ i, NativeSourceLowFreshLabel (family i) :=
      path.computationReplies (answer key unused)
    let request (key : Fin m → Key) := rspIndexedRequest calibration defect modes (originalGraphReticketCoins site (ticket key) coins)
    let refill (key : Fin m → Key) (unused : Unused) : NativeSourceLowFixedPath P S κ L windows family :=
      path.withFreshLabels (request key) (label key unused)
    ∀ (hKeep : r*r ≤ (path.log (r*r)).retained.length) (hRefill : ∀ key u, r*r ≤ ((refill key u).log (r*r)).retained.length)
      (hSmall : tagMinority marks (nativeSourceCopiedOrientation marks copied) ≤ t)
      (witness : ((Fin m → Key) × Qubits m) → Str × Transcript) (logs : ((Fin m → Key) × Qubits m) → RSPAttemptLog),
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let Index (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    let X₀ : NativeSourceOrientationHistory S κ L P.n r Index :=
      {path.orientationHistory (r := r) hFull hKeep input hInput false with copied := copied}
    let X (key : Fin m → Key) (u : Unused) : NativeSourceOrientationHistory S κ L P.n r Index :=
      {(refill key u).orientationHistory (r := r) hFull (hRefill key u) input hInput false with copied := copied}
    let other (key : Fin m → Key) (u : Unused) (i : Fin (r*r)) := ((refill key u).retained (Fin.cast hFull.symm i) true).marked
    let tail (key : Fin m → Key) (u : Unused) := cast (congrArg (cvqcPrivate6_Density P.n) hFull) (refill key u).trailing.2
    let orientation := if conjugate then X₀.graphBankOrientation marks true else X₀.orientation marks
    let minority := nativeSourceMinoritySites r marks orientation
    let hMinor : minority.card ≤ t := by
      have h : tagMinority marks (X₀.orientation marks) ≤ t := hSmall
      change (nativeSourceMinoritySites r marks orientation).card ≤ t
      cases conjugate
      · exact (nativeSourceMinoritySites_card r marks (X₀.orientation marks)).trans_le h
      · exact (nativeSourceMinoritySites_card r marks (X₀.graphBankOrientation marks true)).trans_le
          ((X₀.graphBankOrientation_minority marks true).trans_le h)
    let pauli := nativeSourcePauliReadoutWord minority hMinor q
    let missing := Finset.univ.filter (fun i : Fin (r*r-m) => addr (.inr i) ∈ marks)
    let unusedMarked (j : ↥missing) :=
      let i := order (addr (.inr j.val))
      nativeSourceLowActiveKeptLabel (family i) (path.raw i).2 0
    let free (unused : Unused) (j : {i : Fin (r*r-m) // i ∉ missing}) :=
      unused ⟨j.val,by simpa only [missing,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let completion (u : Unused) := nativeSourceComputationMarkedAnswers missing unusedMarked (free u)
    let ψ (u : Qubits m) := ∏ j : Fin m, (computationSiteLabel ((modes.getD j.val .computational).axis 0) false).unpadded (u j)
    let η (u : Unused) : Qubits (r*r-m) × cvqcPrivate6_Workspace P.n r → ℂ := nativeSourceGraphSpectatorKet hSize marks orientation
      (nativeSourceGraphSpectatorLabelCompletion hSize (X₀.graphLabels marks tags) (completion u)) ψ₀
    let Ref := Qubits (r*r-m) × cvqcPrivate6_Workspace P.n r
    let Raw := (∀ i : Fin (r*r), Qubits 9 ⊕ (Index i × Qubits 9)) ×
      ({j : Fin (nativeSourceWidth P.n (r*r)) // j ∉ Set.range (nativeSourceLiveCore P.n (r*r))} → Bool)
    let Den := Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans Ref 0) ℂ
    let Src := Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × cvqcPrivate6_Workspace P.n r) ℂ
    let sourceOp (tickets : Fin m → cvqcPrivate6_Ticket) (fresh : ∀ i, NativeSourceLowFreshLabel (family i))
        (side : Bool) (z : Raw) : Src :=
      let request := rspIndexedRequest calibration defect modes (originalGraphReticketCoins site tickets coins)
      let p := path.withFreshLabels request fresh
      (nativeSourceOrientationPathOperator (fun i => (p.retained (Fin.cast hFull.symm i) side).ideal)
        D Index (fun i => (p.retained (Fin.cast hFull.symm i) side).marked) copied
        (cast (congrArg (cvqcPrivate6_Density P.n) hFull) p.trailing.2) z).submatrix id (nativeSourceMajorityOperatorBasis P.n r)
    let E := mbqcOriginalRosterInputEquiv plans Ref
    let normalized : Src → Den := protocolNativeGraphSourceEntryCipher plans hSize conjugate pauli minority.card t
    let graphProver : Prover := ⟨P.n,if conjugate then P.conjugated.steps else P.steps⟩
    let spectator (u : Unused) := if conjugate then star (η u) else η u
    ∃ (left right : Letters → Raw → Src) (allowL allowR : Letters → Prop) (A B : (Fin m → Axis) → Raw → Src),
      (∀ book : MBQCOriginalRosterKeys plans 0,
        let key := mbqcOriginalRosterInputKeysEquiv plans book
        let axes (j : Fin m) := (nativeSourceComputationKeyAxisReply (mode j) (key j)).1
        (allowL (describe book) ↔ guard key) ∧ (allowR (describe book) ↔ guard key) ∧
          (∀ z, left (describe book) z = if guard key then A axes z else 0) ∧
          ∀ z, right (describe book) z = if guard key then B axes z else 0) ∧
      (∀ (tickets : Fin m → cvqcPrivate6_Ticket) (fresh : ∀ i, NativeSourceLowFreshLabel (family i)),
        let axes (j : Fin m) := (modes.getD j.val .computational).axis (bitsEquivFin 2 (tickets j).1.1)
        A axes = sourceOp tickets fresh false ∧ B axes = sourceOp tickets fresh true) ∧
      ∀ (seed : (Fin m → Key) × Qubits m) (u : Unused) (o : O), guard seed.1 →
        let letters := describe ((mbqcOriginalRosterInputKeysEquiv plans).symm seed.1)
        let leftArm (z : Raw) := normalized (left letters z)
        let rightArm (z : Raw) := normalized (right letters z)
        protocolNativeGraphSourcePauliOnSeed (S := S) (κ := κ) (L := L) (r := r) (t := t) (I := Index)
          front prior V P lam C stop sourceBits decode o plans hSize (X seed.1 u) marks tags (other seed.1 u) (tail seed.1 u)
          hSmall ψ₀ conjugate q (witness seed) (logs seed) =
        protocolNativeGraphSourcePauliSeedReadout front prior V graphProver lam C stop sourceBits r
          decode o plans (witness seed) (logs seed) E ψ (spectator u) leftArm rightArm := by
  intro m pick windows family path hSlot hFull D hD hRequest hSize hFit site mode marked equator comp Letters describe addr
    word Unused guard order ticket answer label request refill hKeep hRefill hSmall witness logs
    input hInput Index X₀ X other tail orientation minority hMinor pauli missing unusedMarked free completion ψ η Ref Raw Den Src sourceOp E normalized
    graphProver spectator
  let referenceLabel (key : Fin m → Key) := label key (fun _ => false)
  have hLeft := path.reticketGraph_guardedFourierOperator P calibration defect modes coins plans (r*r) hModes.symm hSlot
    hFull D hD referenceLabel word copied false
  have hRight := path.reticketGraph_guardedFourierOperator P calibration defect modes coins plans (r*r) hModes.symm hSlot
    hFull D hD referenceLabel word copied true
  obtain ⟨F,allowL,A,hF,hA⟩ := hLeft
  obtain ⟨G,allowR,B,hG,hB⟩ := hRight
  let lift (K : Raw → Matrix (Qubits P.n) (Qubits P.n × (NativeSourceUnreadBank (r*r) 0 → Qubits 9)) ℂ) (z : Raw) : Src :=
    (K z).submatrix id (nativeSourceMajorityOperatorBasis P.n r)
  let left (ν : Letters) (z : Raw) : Src := lift (F ν) z
  let right (ν : Letters) (z : Raw) : Src := lift (G ν) z
  refine ⟨left,right,allowL,allowR,fun a => lift (A a),fun a => lift (B a),?_,?_,?_⟩
  · intro book key axes
    have hf := hF book
    have hg := hG book
    refine ⟨hf.2.1,hg.2.1,?_,?_⟩
    · intro z
      unfold left
      rw [hf.2.2]
      by_cases h : guard key
      · rw [if_pos h,if_pos h]
      · rw [if_neg h,if_neg h]
        rfl
    · intro z
      unfold right
      rw [hg.2.2]
      by_cases h : guard key
      · rw [if_pos h,if_pos h]
      · rw [if_neg h,if_neg h]
        rfl
  · intro tickets fresh axes
    exact ⟨congrArg lift (hA tickets fresh),congrArg lift (hB tickets fresh)⟩
  intro seed unused o hGuard letters leftArm rightArm
  let key := seed.1
  let book := (mbqcOriginalRosterInputKeysEquiv plans).symm key
  have hBook : mbqcOriginalRosterInputKeysEquiv plans book = key := (mbqcOriginalRosterInputKeysEquiv plans).apply_symm_apply key
  have hMarked (i : Fin windows.before.length) : (family i).isSome = true ↔ order.symm i ∈ marks := by
    change (family i).isSome = true ↔ (rspTagVertexOrder r).symm (Fin.cast hFull i) ∈ marks
    have h := (hD (Fin.cast hFull i)).symm
    simpa only [D,Finset.mem_map_equiv,Fin.cast_cast,Fin.cast_eq_self] using h
  have hUnused := nativeSourceOriginalGraphUnusedAnswers_complete P pick marks hFull hSize hMarked path
    (fun j => (ticket key j).1.2) unused
  have hSpectator := path.graphTickets_spectatorCompletion P calibration defect modes hModes coins plans marks tags input hInput
    copied ψ₀ (r*r) hModes.symm hSlot hFull (ticket key) (answer key unused) hRequest hKeep (hRefill key unused)
  have hKet : nativeSourceGraphSpectatorKet hSize marks orientation ((X key unused).graphLabels marks tags) ψ₀ = η unused := by
    have h := hSpectator.1 orientation
    change _ = nativeSourceGraphSpectatorKet hSize marks orientation
      (nativeSourceGraphSpectatorLabelCompletion hSize (X₀.graphLabels marks tags) _) ψ₀ at h
    exact h.trans (congrArg (fun u => nativeSourceGraphSpectatorKet hSize marks orientation
      (nativeSourceGraphSpectatorLabelCompletion hSize (X₀.graphLabels marks tags) u) ψ₀) hUnused)
  have hClear := funext hSpectator.2
  have hFbook := hF book
  have hGbook := hG book
  have hYes : (fun j : ↥(mbqcOriginalActiveMarkedSlots plans (hSlot.trans hFull.le) D) =>
      (nativeSourceComputationKeyAxisReply
        (decide (modes.getD j.val.val .computational = .computational)) (key j.val)).2) = word := hGuard
  -- The identical original retained call supplies the ideal part on either side.
  -- The right marked Kraus row is selected independently of that ideal part.
  have hIdeal (i : Fin (r*r)) := ((refill key unused).retained_ideal_side (Fin.cast hFull.symm i)).symm
  let base := refill key (fun _ => false)
  have hReplay : base.withFreshLabels (request key) (label key unused) = refill key unused := by
    unfold base refill NativeSourceLowFixedPath.withFreshLabels
    dsimp only
    rw [Equiv.apply_symm_apply]
  let op (p : NativeSourceLowFixedPath P S κ L windows family) (side : Bool) :=
    nativeSourceOrientationPathOperator (fun i => (p.retained (Fin.cast hFull.symm i) side).ideal)
      D Index (fun i => (p.retained (Fin.cast hFull.symm i) side).marked) copied
      (cast (congrArg (cvqcPrivate6_Density P.n) hFull) p.trailing.2)
  have hOp (side : Bool) : op (refill key unused) side = op base side := by
    have h := base.withFreshLabels_orientationPathOperator hFull (request key) (label key unused) D hD
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) copied side
    change op (base.withFreshLabels (request key) (label key unused)) side = op base side at h
    exact (congrArg (fun p => op p side) hReplay).symm.trans h
  rw [hBook] at hFbook hGbook
  have hSmallX : tagMinority marks ((X seed.1 unused).orientation marks) ≤ t := hSmall
  change protocolNativeGraphSourcePauliOnSeed front prior V P lam C stop sourceBits decode o plans hSize
    (X seed.1 unused) marks tags (other seed.1 unused) (tail seed.1 unused) hSmallX ψ₀ conjugate q (witness seed) (logs seed) = _
  unfold protocolNativeGraphSourcePauliOnSeed
  dsimp only
  cases conjugate <;> simp only [graphProver,spectator,if_true,if_false,Bool.false_eq_true] at *
  all_goals
    first
    | have h : nativeSourceGraphSpectatorKet hSize marks ((X seed.1 unused).orientation marks) ((X seed.1 unused).graphLabels marks tags) ψ₀ = η unused := hKet
      rw [h]
    | have h : nativeSourceGraphSpectatorKet hSize marks ((X seed.1 unused).graphBankOrientation marks true) ((X seed.1 unused).graphLabels marks tags) ψ₀ = η unused := hKet
      rw [h]
    rw [hClear]
    congr 1
    · funext z
      unfold leftArm left
      rw [hFbook.1,if_pos hYes]
      -- The same raw ciphertext map is used at every unused first reply word.
      exact congrArg (fun f => normalized (lift f z)) (hOp false)
    · funext z
      unfold rightArm right
      rw [hGbook.1,if_pos hYes]
      have h := hOp true
      unfold op at h
      have hIdealFun : (fun i : Fin (r*r) => ((refill key unused).retained (Fin.cast hFull.symm i) true).ideal) =
          fun i : Fin (r*r) => ((refill key unused).retained (Fin.cast hFull.symm i) false).ideal := (funext hIdeal).symm
      conv at h => lhs; rw [hIdealFun]
      exact congrArg (fun f => normalized (lift f z)) h

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedObserver


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open RSPMBQCSharedReplay Distillation MBQCPadWord
open scoped Classical Matrix

attribute [local irreducible] protocolPreparationFrontSetup protocolScale commonInput
  protocolNativeTargetCutOutput NativeFixedTranscript.Path

private abbrev cvqcPrivate7_Seed (p : List MBQCCopyPlan) := (Fin (mbqcPlanVertices p) → Key) × Qubits (mbqcPlanVertices p)

set_option linter.defProp false in
/-- Build the common physical selected-row chart from the original
roster alone. The zero key table supplies the typed geometry for
every rank tuple, including tuples with no accepted raw graph path. -/
noncomputable def protocolNativeOriginalGraph_geometryRoster
    {Pprep : ℕ → TargetCircuit → Prover} {offset geometry physicalBase : Str → Str}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (family : ℕ → TargetCircuit → PublicSource) (b : ℕ) (suffix : Str → Str)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) :=
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let c := protocolCoinPrecision μ
    let boundary := (offset x).length
    let π := protocolPrivatePermutation lam C boundary tape
    let jobs := protocolPreparationJobs lam C
    let tapes := protocolPreparationRunTapes lam C boundary tape
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let start := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let count := ((mbqcVerifierCopies 0 0 start plans).map MBQCVerifierCopy.terminalRounds).sum
    (show FourRosterReplay v d c (physicalBase x).length (Pprep lam C).n start
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes (List.replicate count []) from by
      have hPlans : preparationRosterPlans v d c π jobs tapes = plans := by
        unfold plans π tapes protocolRosterPlansFromTape protocolPrivatePermutation
        rfl
      refine ⟨(protocolPreparationRunTapes_length lam C boundary tape).symm,?_,?_,?_,protocolFourSlots_fit lam C⟩
      · rw [hPlans]
        exact (hLayout lam C).2.2 tape
      · rw [hPlans,List.length_replicate]
      · intro u hu
        rw [List.eq_of_mem_replicate hu]
        exact Nat.zero_le 2)

set_option linter.defProp false in
/-- Use the actual original cut at every selected pad table of a fixed
ranked source witness family. The observer represents every genuine
accepted seed and supplies the complete normalized Pauli and graph
Fourier output. -/
noncomputable def protocolNativeGraphSourcePauliSeedReadout_originalRecords_onRoster {O Ref : Type*}
    [Fintype O] [DecidableEq O] [Fintype Ref] [DecidableEq Ref]
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config source geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hCap : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (referenceTape : Str) (priorLog : RSPAttemptLog) (decode : Str → Option O)
    {base ambient gates reports : ℕ} {recorded : List Str} :=
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let c := protocolCoinPrecision μ
    let boundary := (offset x).length
    let π := protocolPrivatePermutation lam C boundary referenceTape
    let jobs := protocolPreparationJobs lam C
    let tapes := protocolPreparationRunTapes lam C boundary referenceTape
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    letI : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let stop := 2*N
    let start := stop+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let cap := V.msgBound x
    let bell := P.steps[stop]?
    let msg := (rspVerifierTagMessage p.side priorLog).take cap
    fun (R : FourRosterReplay v d c base ambient start gates reports π jobs tapes recorded)
      (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
      (w : cvqcPrivate7_Seed plans → Str × Transcript) (log : cvqcPrivate7_Seed plans → RSPAttemptLog)
      (hFamily : ∀ s, ProtocolSourceLogRealized S p cap ((w s).1.drop bits) (log s) (w s) ∧
        (w s).1.drop boundary = referenceTape.drop boundary ∧
        protocolRosterPlansFromTape lam C boundary (w s).1 = plans ∧
        originalRSPGraphSeed plans (log s) (w s).1 bits = s ∧ p.modes.length ≤ (log s).retained.length ∧
        rspAttemptChecks p.calibration p.defect p.modes.length (log s) = true ∧
        rspVerifierTagMessage p.side (log s) = rspVerifierTagMessage p.side priorLog ∧
        ∀ raw, rspTagReplyAccepted p.side (log s) raw = rspTagReplyAccepted p.side priorLog raw) =>
      have hSeed (s : cvqcPrivate7_Seed plans) : originalRSPGraphSeed plans (log s) (w s).1 bits = s := (hFamily s).2.2.2.1
      have hMessage (s : cvqcPrivate7_Seed plans) : rspVerifierTagMessage p.side (log s) = rspVerifierTagMessage p.side priorLog :=
        (hFamily s).2.2.2.2.2.2.1
      have hBell (s : cvqcPrivate7_Seed plans) (raw : Str) : rspTagReplyAccepted p.side (log s) raw = rspTagReplyAccepted p.side priorLog raw :=
        (hFamily s).2.2.2.2.2.2.2 raw
      let hRead := protocolNativeGraphSourcePauliSeedReadout_originalRecords (Ref := Ref) front prior V P lam C stop bits p.side
        decode plans hCols w log priorLog R.originalRosterTerminalByLeaf hSeed hMessage hBell
      (show ∃ observe,
        protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref) front prior V P lam C stop p.side
          decode plans hCols w priorLog R.originalRosterTerminalByLeaf observe ∧
        protocolNativeGraphOriginalRecordedObserverRepresents (Ref := Ref) front prior V P lam C stop p.side
          decode plans hCols w priorLog R.originalRosterTerminalByLeaf observe ∧ _ from
        hRead fun a edge terminal hAccepted =>
          protocolNativeGraphSourceBellReadout_rawObserver (Ref := Ref) hFront hAuth hLayout hRun hFour hCCZ hTarget
            hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior P lam C referenceTape priorLog decode
            R hCols edge terminal w log (msg,reply bell a) hFamily hAccepted)

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineAuthenticatedCell


set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 15800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolNativePristinePhysicalSourceBranch protocolNativeGraphSourcePauliOnSeed
  protocolNativeGraphSourcePauliSeedReadout protocolNativeGraphSourcePhysicalPauliReadout
  protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput

private abbrev cvqcPrivate8_Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev cvqcPrivate8_Seed (m : ℕ) := (Fin m → Key) × Qubits m
private abbrev cvqcPrivate8_GraphRef (n r m : ℕ) := Qubits (r*r-m) × (Qubits n × (RSPTagVertex r × Fin 8 → Bool))
private abbrev cvqcPrivate8_RawArm (n r : ℕ) (I : Fin (r*r) → Type) :=
  (∀ i : Fin (r*r), Qubits 9 ⊕ (I i × Qubits 9)) ×
    ({j : Fin (nativeSourceWidth n (r*r)) // j ∉ Set.range (nativeSourceLiveCore n (r*r))} → Bool)

/-- On a full scored original raw source cell, the original verifier's
physical branch average is the corresponding guarded graph seed mean.
All replay witnesses are obtained from the actual source log and
the same post-graph ranked preparation tape. -/
theorem protocolNativePristinePhysicalSourceBranch_authenticatedCell {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config source geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hCap : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O) (referenceTape : Str)
    {t : ℕ} (q : Fin t → Fin 4) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let hPublic := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
    let r := p.side
    let _ : NeZero r := ⟨hPublic.2.2.2.1.ne'⟩
    let K := p.modes.length
    let hK : K = r*r := hPublic.2.2.2.2
    let N := rspAttemptCount p.calibration K p.defect
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let cap := V.msgBound x
    let after := referenceTape.drop boundary
    ∀ (advice : RSPPreparedSourceAdvice S p.security p.depth cap) (hCode : p.evalCode = sourceCircuit.code)
      {packetSize data gates reports : ℕ} (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap →
    ∀ (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (copied : Fin (r*r) → Bool) (setup : Fin N → RSPAttemptSetupCoins p.bits)
      (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth),
    let coins := rspSourceSectionCoins setup cipher
    let pick := rspIndexedChoice p.calibration K p.defect coins
    let windows := rspSourceKeepWindows pick (r*r) N
    ∀ {defects : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S p.security p.depth windows defects)
      (hSlot : m ≤ windows.before.length) (hFull : windows.before.length = r*r)
      (hMarked : ∀ i, (defects i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks),
    path.request = rspIndexedRequest p.calibration p.defect p.modes coins →
    path.decode = sourceFirstDecoder p.evalCode → rspAttemptChecks p.calibration p.defect K (path.log K) = true →
    let hSize : m ≤ r*r := hSlot.trans hFull.le
    let hFit : m ≤ (rspKeptIndices pick (r*r) N).length :=
      hSlot.trans (by rw [← (rspSourceKeepWindows_spec pick (r*r) N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick (r*r) N m hFit
    let mode (j : Fin m) := decide (p.modes.getD j.val .computational = .computational)
    let addr := nativeSourceGraphPrefixAddresses hSize
    let active := Finset.univ.filter (fun i : Fin m => addr (.inl i) ∈ marks)
    let Comp := NativeSourcePristineSite r marks → Bool
    let Unused := {j : Fin (r*r-m) // addr (.inr j) ∉ marks} → Bool
    let AxisBook := Fin m → Qubits 2
    let Pad := Fin m → Qubits 4
    let Mask := Qubits m
    let F := nativeSourceOriginalGraphPristineAnswerEquiv hSize marks
    let word (j : ↥active) := nativeSourceLowActiveKeptLabel (defects (j.val.castLE hSlot))
      (path.raw (j.val.castLE hSlot)).2 0
    let bitsAt (comp : Comp) (j : {i : Fin m // i ∉ active}) :=
      (F comp).1 ⟨j.val,by simpa only [active,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let ticket (axis : AxisBook) (comp : Comp) (pad : Pad) (j : Fin m) :=
      ((axis j,nativeSourceComputationMarkedAnswers active word (bitsAt comp) j),pad j)
    let unused (u : Unused) (i : Fin windows.before.length) :=
      nativeSourceGraphUnusedReply hSize marks u ((rspTagVertexOrder r).symm (Fin.cast hFull i))
    let request (c : Fin m → cvqcPrivate8_Ticket) := rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site c coins)
    let answer (c : Fin m → cvqcPrivate8_Ticket) (u : Unused) (i : Fin windows.before.length) :=
      if hi : i.val < m then (c ⟨i.val,hi⟩).1.2 else unused u i
    let refill (c : Fin m → cvqcPrivate8_Ticket) (u : Unused) := path.withFreshLabels (request c) (path.computationReplies (answer c u))
    let hKeep : ∀ c u, r*r ≤ ((refill c u).log (r*r)).retained.length := by
      intro c u
      have h := path.graphTickets_retained_length (N := N) P p.calibration p.defect p.modes coins (r*r) hK.symm hSlot c
        (path.computationReplies (answer c u))
      exact (h.trans hFull).ge
    ∀ (small : tagMinority marks (nativeSourceCopiedOrientation marks copied) ≤ t),
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S p.security p.depth (nativeOriginalRetainedStep P windows false i.val)
    let X (c : Fin m → cvqcPrivate8_Ticket) (u : Unused) : NativeSourceOrientationHistory S p.security p.depth P.n r I :=
      {(refill c u).orientationHistory (r := r) hFull (hKeep c u) input hInput false with copied := copied}
    let other (c : Fin m → cvqcPrivate8_Ticket) (u : Unused) (i : Fin (r*r)) :=
      ((refill c u).retained (Fin.cast hFull.symm i) true).marked
    let tail (c : Fin m → cvqcPrivate8_Ticket) (u : Unused) := cast (congrArg (fun k => Matrix
        (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) hFull) (refill c u).trailing.2
    let majority := nativeSourceMajority r marks (nativeSourceCopiedOrientation marks copied)
    let physical (o : O) (axis : AxisBook) (comp : Comp) (pad : Pad) (mask : Mask) : ℂ :=
      let later := List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after
      let c := ticket axis comp pad
      let u := (F comp).2
      let v := refill c u
      let keep := hKeep c u
      let log := (v.log (r*r)).withCheckedTags r marks tags
      let ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ := NativeSourceLowFixedPath.canonicalOrientationDensity v hFull keep marks copied tags
      let reader : NativeSourceCanonicalBranchReader (S := S) P p N ℂ :=
        protocolNativePristinePhysicalSourceBranch front prior V P lam C p N plans hSize later decode
          (fun i => if i = o then 1 else 0) t q
      let eval := reader pick marks hFull defects hMarked
      eval v keep copied tags log ρ
    let priorLog := (path.log K).withCheckedTags r marks tags
    ∃ (rl : cvqcPrivate8_Seed m → RSPAttemptLog) (rwitness : cvqcPrivate8_Seed m → Str × Transcript),
      (∀ seed, ProtocolSourceLogRealized S p cap ((rwitness seed).1.drop bits) (rl seed) (rwitness seed) ∧
        (rwitness seed).1.drop boundary = after ∧
        protocolRosterPlansFromTape lam C boundary (rwitness seed).1 = plans ∧
        originalRSPGraphSeed plans (rl seed) (rwitness seed).1 bits = seed ∧
        K ≤ (rl seed).retained.length ∧ rspAttemptChecks p.calibration p.defect K (rl seed) = true ∧
        rspVerifierTagMessage r (rl seed) = rspVerifierTagMessage r priorLog ∧
        ∀ raw, rspTagReplyAccepted r (rl seed) raw = rspTagReplyAccepted r priorLog raw) ∧
      ∀ o : O,
        let read (seed : cvqcPrivate8_Seed m) (u : Unused) : ℂ :=
          let c : Fin m → cvqcPrivate8_Ticket := originalRSPGraphSeedTickets mode seed.1
          protocolNativeGraphSourcePauliOnSeed (S := S) (κ := p.security) (L := p.depth) (r := r) (t := t) (I := I)
            front prior V P lam C (Nat.mul 2 N) bits decode o plans hSize
            (X c u) marks tags (other c u) (tail c u) small (zeroState P.n) majority q (rwitness seed) (rl seed)
        (Fintype.card AxisBook : ℂ)⁻¹ • ∑ axis : AxisBook, ∑ comp : Comp,
          (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, (Fintype.card Mask : ℂ)⁻¹ • ∑ mask : Mask, physical o axis comp pad mask =
        ((Fintype.card Comp : ℂ)*(2 : ℂ)^active.card) • ((Fintype.card Unused : ℂ)⁻¹ • ∑ u : Unused,
          (Fintype.card (cvqcPrivate8_Seed m) : ℂ)⁻¹ • ∑ seed : cvqcPrivate8_Seed m,
            if (fun j : ↥active => (nativeSourceComputationKeyAxisReply (mode j.val) (seed.1 j.val)).2) = word then
              read seed u else 0) := by
  intro x boundary plans p hPublic r inst K hK N bits m cap after advice hCode packetSize data gates reports hPackets hReport hNine
    marks tags copied setupCoins cipher coins pick windows defects path hSlot hFull hMarked hRequest hDecode hScore
    hSize hFit site mode addr active Comp Unused AxisBook Pad Mask F word bitsAt ticket unused request answer refill hKeep
    small input hInput I X other tail majority physical priorLog
  let _ : NeZero r := inst
  let Ref := cvqcPrivate8_GraphRef P.n r m
  let Raw := cvqcPrivate8_RawArm P.n r I
  have hReference := protocolNativeGraphSourcePauliSeedReadout_referenceCell (R := Ref) (B := Qubits m) (I := Raw)
    hFront hAuth hLayout hRun hFour hCCZ hTarget hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior P lam C decode referenceTape
  have hSource := hReference advice hCode hPackets hReport hNine
  have hBase := hSource marks tags setupCoins cipher (r*r) hK.symm (defects := defects) path
  have hGeometry := hBase hSlot hFull
  have hRequested := hGeometry hRequest
  have hDecoded := hRequested hDecode
  have hPassed := hDecoded hScore
  let rl : cvqcPrivate8_Seed m → RSPAttemptLog := hPassed.choose
  let rwitness : cvqcPrivate8_Seed m → Str × Transcript := hPassed.choose_spec.choose
  have hFamily := hPassed.choose_spec.choose_spec.1
  have hCell := hPassed.choose_spec.choose_spec.2
  refine ⟨rl,rwitness,hFamily,?_⟩
  intro o
  let G := nativeSourceComputationKeyTableRegroup mode
  have hCompatible (axis : AxisBook) (comp : Comp) (pad : Pad) : ∀ j : Fin m, (defects (j.castLE hSlot)).isSome = true →
      nativeSourceLowActiveKeptLabel (defects (j.castLE hSlot)) (path.raw (j.castLE hSlot)).2 0 = (ticket axis comp pad j).1.2 := by
    have h := nativeSourceOriginalGraphAnswerTickets_raw P pick marks hFull hSlot hMarked path comp
    exact h.2
  have hAt (axis : AxisBook) (comp : Comp) (pad : Pad) (mask : Mask) :=
    hCell (ticket axis comp pad) (unused (F comp).2) mask (hCompatible axis comp pad)
  let actual (axis : AxisBook) (comp : Comp) (pad : Pad) (mask : Mask) : Str × Transcript := (hAt axis comp pad mask).2.1.choose
  let marked := marks.map (rspTagVertexOrder r).toEmbedding
  have hMarks (j : Fin (r*r)) : j ∈ marked ↔ (defects (Fin.cast hFull.symm j)).isSome = true := by
    rw [hMarked,Finset.mem_map_equiv]
    rfl
  have hAveraging := @protocolNativeGraphSourcePhysicalPauliReadout_cellAverage O _ _ S p.security p.depth p.bits N r t inst
    front prior V P lam C (2*N) bits decode o plans p.calibration p.defect p.modes hK (r*r) hK.symm
    coins marks tags copied (zeroState P.n) majority q rwitness rl
  have hRaw := hAveraging (family := defects) path hSlot hFull hMarks hRequest
  have hMean := hRaw small actual
  have hMeanReplay : ∀ axis comp pad mask,
      let c := ticket axis comp pad
      let u := (F comp).2
      let seed : cvqcPrivate8_Seed m := ((G c).1,mask)
      let log := (X c u).log.withCheckedTags r marks tags
      ∀ (P' : Prover) (ψ : Qubits m → ℂ) (η : Ref → ℂ)
        (left right : Raw → Matrix (Qubits P'.n) (MBQCOriginalRosterBasis plans Ref 0) ℂ),
        protocolNativeGraphSourcePauliSeedReadout front prior V P' lam C (2*N) bits r decode o plans
          (actual axis comp pad mask) log (mbqcOriginalRosterInputEquiv plans Ref) ψ η left right =
        protocolNativeGraphSourcePauliSeedReadout front prior V P' lam C (2*N) bits r decode o plans
          (rwitness seed) (rl seed) (mbqcOriginalRosterInputEquiv plans Ref) ψ η left right := by
    intro axis comp pad mask c u seed log P' ψ η left right
    have hAt' := hAt axis comp pad mask
    have hLog : log = ((refill c u).log K).withCheckedTags r marks tags :=
      congrArg (fun k => ((refill c u).log k).withCheckedTags r marks tags) hK.symm
    rw [hLog]
    exact hAt'.2.2 _ hAt'.2.1.choose_spec P' o _ ψ η left right
  have hAverage := hMean hMeanReplay
  refine Eq.trans ?_ hAverage
  apply congrArg ((Fintype.card AxisBook : ℂ)⁻¹ • ·)
  refine Finset.sum_congr rfl fun axis _ => Finset.sum_congr rfl fun comp _ => congrArg ((Fintype.card Pad : ℂ)⁻¹ • ·) ?_
  refine Finset.sum_congr rfl fun pad _ => congrArg ((Fintype.card Mask : ℂ)⁻¹ • ·) ?_
  refine Finset.sum_congr rfl fun mask _ => ?_
  let c := ticket axis comp pad
  let u := (F comp).2
  let later := List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after
  let log := ((refill c u).log (r*r)).withCheckedTags r marks tags
  let seed : cvqcPrivate8_Seed m := ((G c).1,mask)
  have hLog : log = ((refill c u).log K).withCheckedTags r marks tags :=
    congrArg (fun k => ((refill c u).log k).withCheckedTags r marks tags) hK.symm
  have hCellScore : rspAttemptChecks p.calibration p.defect K log = true := by
    rw [hLog]
    exact (hAt axis comp pad mask).1
  have hReal : ProtocolSourceLogRealized S p cap later log (actual axis comp pad mask) := by
    rw [hLog]
    exact (hAt axis comp pad mask).2.1.choose_spec
  let E := mbqcOriginalRosterInputEquiv plans Ref
  let graph (P' : Prover) (w : Str × Transcript) (l : RSPAttemptLog) (ψ : Qubits m → ℂ) (η : Ref → ℂ)
      (a b : Raw → Matrix (Qubits P'.n) (MBQCOriginalRosterBasis plans Ref 0) ℂ) :=
    protocolNativeGraphSourcePauliSeedReadout front prior V P' lam C (2*N) bits r decode o plans w l E ψ η a b
  have hReplay (w : Str × Transcript) (h : ProtocolSourceLogRealized S p cap later log w)
      (P' : Prover) (ψ : Qubits m → ℂ) (η : Ref → ℂ)
      (a b : Raw → Matrix (Qubits P'.n) (MBQCOriginalRosterBasis plans Ref 0) ℂ) :
      graph P' w log ψ η a b = graph P' (rwitness seed) (rl seed) ψ η a b := by
    rw [hLog] at h
    unfold graph
    rw [hLog]
    exact (hAt axis comp pad mask).2.2 w h P' o E ψ η a b
  have hPhysical := protocolNativePristinePhysicalSourceBranch_replayOnSeed front prior V P lam C p N plans hSize later
    decode t q o pick marks hFull defects hMarked (refill c u) (hKeep c u) copied tags (rwitness seed) (rl seed)
    small hCellScore ⟨actual axis comp pad mask,hReal⟩ hReplay
  let w := actual axis comp pad mask
  have hRep := protocolNativeGraphSourcePhysicalPauliReadout_representative front prior V P lam C w.1 (2*N) bits w.2
    decode o plans hSize (X c u) marks tags (other c u) (tail c u) small (zeroState P.n) majority q (rwitness seed) (rl seed)
    (hReplay w hReal)
  exact hPhysical.trans hRep.symm

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineAuthenticatedSchedule


set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolNativePristinePhysicalSourceBranch protocolNativeGraphSourcePauliOnSeed
  protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput

private abbrev cvqcPrivate9_Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev cvqcPrivate9_Seed (m : ℕ) := (Fin m → Key) × Qubits m

/-- The exact authenticated source cell can be read on any named
schedule proved to equal its literal keep schedule. This keeps the
dependent retained-window chart intact for callers. -/
theorem protocolNativePristinePhysicalSourceBranch_authenticatedSchedule {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config source geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hCap : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O) (referenceTape : Str)
    {t : ℕ} (q : Fin t → Fin 4) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let originalSetup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    ∀ (p : RSPPublicSetup) (hp : p = originalSetup),
    let hPublic : p.Valid :=
      hp.symm ▸ protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
    let r := p.side
    let _ : NeZero r := ⟨hPublic.2.2.2.1.ne'⟩
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let cap := V.msgBound x
    let after := referenceTape.drop boundary
    ∀ (_advice : RSPPreparedSourceAdvice S p.security p.depth cap) (_hCode : p.evalCode = sourceCircuit.code)
      {packetSize data gates reports : ℕ} (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap →
    ∀ (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (copied : Fin (r*r) → Bool) (setup : Fin N → RSPAttemptSetupCoins p.bits)
      (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth),
    let coins := rspSourceSectionCoins setup cipher
    ∀ (pick : ℕ → Bool) (hPick : rspIndexedChoice p.calibration K p.defect coins = pick),
    let windows := rspSourceKeepWindows pick (r*r) N
    ∀ {defects : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S p.security p.depth windows defects)
      (hSlot : m ≤ windows.before.length) (hFull : windows.before.length = r*r)
      (hMarked : ∀ i, (defects i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks),
    path.request = rspIndexedRequest p.calibration p.defect p.modes coins →
    path.decode = sourceFirstDecoder p.evalCode → rspAttemptChecks p.calibration p.defect K (path.log K) = true →
    let hSize : m ≤ r*r := hSlot.trans hFull.le
    let hFit : m ≤ (rspKeptIndices pick (r*r) N).length :=
      hSlot.trans (by rw [← (rspSourceKeepWindows_spec pick (r*r) N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick (r*r) N m hFit
    let mode (j : Fin m) := decide (p.modes.getD j.val .computational = .computational)
    let addr := nativeSourceGraphPrefixAddresses hSize
    let active := Finset.univ.filter (fun i : Fin m => addr (.inl i) ∈ marks)
    let Comp := NativeSourcePristineSite r marks → Bool
    let Unused := {j : Fin (r*r-m) // addr (.inr j) ∉ marks} → Bool
    let AxisBook := Fin m → Qubits 2
    let Pad := Fin m → Qubits 4
    let Mask := Qubits m
    let F := nativeSourceOriginalGraphPristineAnswerEquiv hSize marks
    let word (j : ↥active) := nativeSourceLowActiveKeptLabel (defects (j.val.castLE hSlot))
      (path.raw (j.val.castLE hSlot)).2 0
    let bitsAt (comp : Comp) (j : {i : Fin m // i ∉ active}) :=
      (F comp).1 ⟨j.val,by simpa only [active,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let ticket (axis : AxisBook) (comp : Comp) (pad : Pad) (j : Fin m) :=
      ((axis j,nativeSourceComputationMarkedAnswers active word (bitsAt comp) j),pad j)
    let unused (u : Unused) (i : Fin windows.before.length) :=
      nativeSourceGraphUnusedReply hSize marks u ((rspTagVertexOrder r).symm (Fin.cast hFull i))
    let request (c : Fin m → cvqcPrivate9_Ticket) := rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site c coins)
    let answer (c : Fin m → cvqcPrivate9_Ticket) (u : Unused) (i : Fin windows.before.length) :=
      if hi : i.val < m then (c ⟨i.val,hi⟩).1.2 else unused u i
    let refill (c : Fin m → cvqcPrivate9_Ticket) (u : Unused) := path.withFreshLabels (request c) (path.computationReplies (answer c u))
    let hKeep : ∀ c u, r*r ≤ ((refill c u).log (r*r)).retained.length := by
      intro c u
      have hRequest : sourceRequestPrepares (refill c u).request = pick :=
        (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes (originalGraphReticketCoins site c coins)).trans hPick
      have hSchedule : windows.before.map Prod.snd =
          rspKeptIndices (sourceRequestPrepares (refill c u).request) (r*r) N := by
        rw [hRequest]
        exact (rspSourceKeepWindows_spec pick (r*r) N).1
      exact ((((refill c u).retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule).trans hFull)).ge
    ∀ (small : tagMinority marks (nativeSourceCopiedOrientation marks copied) ≤ t),
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S p.security p.depth (nativeOriginalRetainedStep P windows false i.val)
    let X (c : Fin m → cvqcPrivate9_Ticket) (u : Unused) : NativeSourceOrientationHistory S p.security p.depth P.n r I :=
      {(refill c u).orientationHistory (r := r) hFull (hKeep c u) input hInput false with copied := copied}
    let other (c : Fin m → cvqcPrivate9_Ticket) (u : Unused) (i : Fin (r*r)) :=
      ((refill c u).retained (Fin.cast hFull.symm i) true).marked
    let tail (c : Fin m → cvqcPrivate9_Ticket) (u : Unused) := cast (congrArg (fun k => Matrix
        (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) hFull) (refill c u).trailing.2
    let majority := nativeSourceMajority r marks (nativeSourceCopiedOrientation marks copied)
    let physical (o : O) (axis : AxisBook) (comp : Comp) (pad : Pad) (mask : Mask) : ℂ :=
      let later := List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after
      let c := ticket axis comp pad
      let u := (F comp).2
      let v := refill c u
      let keep := hKeep c u
      let log := (v.log (r*r)).withCheckedTags r marks tags
      let ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ := NativeSourceLowFixedPath.canonicalOrientationDensity v hFull keep marks copied tags
      let reader : NativeSourceCanonicalBranchReader (S := S) P p N ℂ :=
        protocolNativePristinePhysicalSourceBranch front prior V P lam C p N plans hSize later decode
          (fun i => if i = o then 1 else 0) t q
      let eval := reader pick marks hFull defects hMarked
      eval v keep copied tags log ρ
    let priorLog := (path.log K).withCheckedTags r marks tags
    ∃ (rl : cvqcPrivate9_Seed m → RSPAttemptLog) (rwitness : cvqcPrivate9_Seed m → Str × Transcript),
      (∀ seed, ProtocolSourceLogRealized S p cap ((rwitness seed).1.drop bits) (rl seed) (rwitness seed) ∧
        (rwitness seed).1.drop boundary = after ∧
        protocolRosterPlansFromTape lam C boundary (rwitness seed).1 = plans ∧
        originalRSPGraphSeed plans (rl seed) (rwitness seed).1 bits = seed ∧
        K ≤ (rl seed).retained.length ∧ rspAttemptChecks p.calibration p.defect K (rl seed) = true ∧
        rspVerifierTagMessage r (rl seed) = rspVerifierTagMessage r priorLog ∧
        ∀ raw, rspTagReplyAccepted r (rl seed) raw = rspTagReplyAccepted r priorLog raw) ∧
      ∀ o : O,
        let read (seed : cvqcPrivate9_Seed m) (u : Unused) : ℂ :=
          let c : Fin m → cvqcPrivate9_Ticket := originalRSPGraphSeedTickets mode seed.1
          protocolNativeGraphSourcePauliOnSeed (S := S) (κ := p.security) (L := p.depth) (r := r) (t := t) (I := I)
            front prior V P lam C (Nat.mul 2 N) bits decode o plans hSize
            (X c u) marks tags (other c u) (tail c u) small (zeroState P.n) majority q (rwitness seed) (rl seed)
        (Fintype.card AxisBook : ℂ)⁻¹ • ∑ axis : AxisBook, ∑ comp : Comp,
          (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, (Fintype.card Mask : ℂ)⁻¹ • ∑ mask : Mask, physical o axis comp pad mask =
        ((Fintype.card Comp : ℂ)*(2 : ℂ)^active.card) • ((Fintype.card Unused : ℂ)⁻¹ • ∑ u : Unused,
          (Fintype.card (cvqcPrivate9_Seed m) : ℂ)⁻¹ • ∑ seed : cvqcPrivate9_Seed m,
            if (fun j : ↥active => (nativeSourceComputationKeyAxisReply (mode j.val) (seed.1 j.val)).2) = word then
              read seed u else 0) := by
  intro x boundary plans originalSetup p hp hPublic r inst K N bits m cap after advice hCode packetSize data gates reports hPackets hReport hNine
    marks tags copied setupCoins cipher coins pick hPick
  subst pick
  subst p
  have hAuthenticated := @protocolNativePristinePhysicalSourceBranch_authenticatedCell O _ _ S b front beforeCCZ prior V
    Pprep suffix setup offset config source geometry physicalBase bank retained family split tracks hFront hAuth hLayout hRun hFour hCCZ
    hTarget hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior P lam C decode referenceTape t q
  have hAdvised := @hAuthenticated advice hCode packetSize data gates reports hPackets hReport hNine
  have hMarks := hAdvised marks
  have hTags := hMarks tags
  have hCopied := hTags copied
  have hSetup := hCopied setupCoins
  exact fun {defects} => @hSetup cipher defects

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineRecordedCell


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 13000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord Distillation RSPMBQCSharedReplay
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolNativeGraphSourcePauliOnSeed
  protocolNativeGraphSourcePauliSeedReadout protocolNativeGraphSourcePhysicalPauliReadout
  protocolPreparationFrontSetup protocolNativeTargetCutOutput originalGraphSeedHistory
  NativeFixedTranscript.Path commonInput preparationRosterPlans protocolPreparationJobs
  protocolNativeOriginalGraph_geometryRoster

private abbrev cvqcPrivate10_Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev cvqcPrivate10_Seed (m : ℕ) := (Fin m → Key) × Qubits m
private abbrev cvqcPrivate10_Workspace (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev cvqcPrivate10_GraphRef (n r m : ℕ) := Qubits (r*r-m) × cvqcPrivate10_Workspace n r
private abbrev cvqcPrivate10_RawArm (n r : ℕ) (I : Fin (r*r) → Type) :=
  (∀ i : Fin (r*r), Qubits 9 ⊕ (I i × Qubits 9)) ×
    ({j : Fin (nativeSourceWidth n (r*r)) // j ∉ Set.range (nativeSourceLiveCore n (r*r))} → Bool)

private abbrev cvqcPrivate10_OriginalSelectedRows (lam : ℕ) (C : TargetCircuit) :=
  let μ : ℕ := protocolScale lam C.encode.length
  let v : ℕ := Nat.clog 3 (μ^3)
  let d : ℕ := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let jobs := protocolPreparationJobs lam C
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)

@[instance_reducible] private noncomputable def cvqcPrivate10_originalSelectedRowsFintype (lam : ℕ) (C : TargetCircuit) :
    Fintype (cvqcPrivate10_OriginalSelectedRows lam C) := by
  unfold cvqcPrivate10_OriginalSelectedRows
  infer_instance

/-- The joint original source rectangles, supported selected graph
reader, and exact guarded seed mean at a single authenticated cell. -/
def ProtocolNativePristineSeedReadoutRecorded {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix offset geometry physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O) (referenceTape : Str)
    {t : ℕ} (q : Fin t → Fin 4) (Result : Prop) : Prop :=
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let hPublic := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
    let r := p.side
    let _ : NeZero r := ⟨hPublic.2.2.2.1.ne'⟩
    let K := p.modes.length
    let hK : K = r*r := hPublic.2.2.2.2
    let N := rspAttemptCount p.calibration K p.defect
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let cap := V.msgBound x
    let after := referenceTape.drop boundary
    ∀ (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (copied : Fin (r*r) → Bool) (setup : Fin N → RSPAttemptSetupCoins p.bits)
      (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth),
    let coins := rspSourceSectionCoins setup cipher
    let pick := rspIndexedChoice p.calibration K p.defect coins
    let windows := rspSourceKeepWindows pick (r*r) N
    ∀ {defects : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S p.security p.depth windows defects)
      (hSlot : m ≤ windows.before.length) (hFull : windows.before.length = r*r)
      (hMarked : ∀ i, (defects i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks),
    ∀ (hRequested : path.request = rspIndexedRequest p.calibration p.defect p.modes coins),
    let hSize : m ≤ r*r := hSlot.trans hFull.le
    let hFit : m ≤ (rspKeptIndices pick (r*r) N).length :=
      hSlot.trans (by rw [← (rspSourceKeepWindows_spec pick (r*r) N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick (r*r) N m hFit
    let mode (j : Fin m) := decide (p.modes.getD j.val .computational = .computational)
    let addr := nativeSourceGraphPrefixAddresses hSize
    let active := Finset.univ.filter (fun i : Fin m => addr (.inl i) ∈ marks)
    let Unused := {j : Fin (r*r-m) // addr (.inr j) ∉ marks} → Bool
    let word (j : ↥active) := nativeSourceLowActiveKeptLabel (defects (j.val.castLE hSlot))
      (path.raw (j.val.castLE hSlot)).2 0
    let unused (u : Unused) (i : Fin windows.before.length) :=
      nativeSourceGraphUnusedReply hSize marks u ((rspTagVertexOrder r).symm (Fin.cast hFull i))
    let request (c : Fin m → cvqcPrivate10_Ticket) := rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site c coins)
    let answer (c : Fin m → cvqcPrivate10_Ticket) (u : Unused) (i : Fin windows.before.length) :=
      if hi : i.val < m then (c ⟨i.val,hi⟩).1.2 else unused u i
    let refill (c : Fin m → cvqcPrivate10_Ticket) (u : Unused) := path.withFreshLabels (request c) (path.computationReplies (answer c u))
    let hKeep : ∀ c u, r*r ≤ ((refill c u).log (r*r)).retained.length := by
      intro c u
      have h := path.graphTickets_retained_length (N := N) P p.calibration p.defect p.modes coins (r*r) hK.symm hSlot c
        (path.computationReplies (answer c u))
      exact (h.trans hFull).ge
    ∀ (small : tagMinority marks (nativeSourceCopiedOrientation marks copied) ≤ t)
      (hKeepBase : r*r ≤ (path.log (r*r)).retained.length),
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S p.security p.depth (nativeOriginalRetainedStep P windows false i.val)
    let X (c : Fin m → cvqcPrivate10_Ticket) (u : Unused) : NativeSourceOrientationHistory S p.security p.depth P.n r I :=
      {(refill c u).orientationHistory (r := r) hFull (hKeep c u) input hInput false with copied := copied}
    let other (c : Fin m → cvqcPrivate10_Ticket) (u : Unused) (i : Fin (r*r)) :=
      ((refill c u).retained (Fin.cast hFull.symm i) true).marked
    let tail (c : Fin m → cvqcPrivate10_Ticket) (u : Unused) := cast (congrArg (fun k => Matrix
        (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) hFull) (refill c u).trailing.2
    let majority := nativeSourceMajority r marks (nativeSourceCopiedOrientation marks copied)
    let priorLog := (path.log K).withCheckedTags r marks tags
    ∀ (log : cvqcPrivate10_Seed m → RSPAttemptLog) (w : cvqcPrivate10_Seed m → Str × Transcript),
    (∀ seed, ProtocolSourceLogRealized S p cap ((w seed).1.drop bits) (log seed) (w seed) ∧
      (w seed).1.drop boundary = after ∧ protocolRosterPlansFromTape lam C boundary (w seed).1 = plans ∧
      originalRSPGraphSeed plans (log seed) (w seed).1 bits = seed ∧ K ≤ (log seed).retained.length ∧
      rspAttemptChecks p.calibration p.defect K (log seed) = true ∧
      rspVerifierTagMessage r (log seed) = rspVerifierTagMessage r priorLog ∧
      ∀ raw, rspTagReplyAccepted r (log seed) raw = rspTagReplyAccepted r priorLog raw) →
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let marked := mbqcOriginalActiveMarkedSlots plans hSize D
    let equator := marked.filter fun j => mode j = false
    let comp := marked.filter fun j => mode j = true
    let Letters : Type := (Fin equator.card → ZMod 8) × (Fin comp.card → ZMod 2)
    let describe := mbqcOriginalRosterSourceDescriptions (mbqcOriginalGraphMarkedEmbedding plans equator)
      (mbqcOriginalGraphMarkedEmbedding plans comp)
    let X₀ : NativeSourceOrientationHistory S p.security p.depth P.n r I :=
      {path.orientationHistory (r := r) hFull hKeepBase input hInput false with copied := copied}
    let orientation := if majority then X₀.graphBankOrientation marks true else X₀.orientation marks
    let minority := nativeSourceMinoritySites r marks orientation
    let hMinor : minority.card ≤ t := by
      have h : tagMinority marks (X₀.orientation marks) ≤ t := small
      unfold minority orientation
      split
      · exact (nativeSourceMinoritySites_card r marks (X₀.graphBankOrientation marks true)).trans_le
          ((X₀.graphBankOrientation_minority marks true).trans_le h)
      · exact (nativeSourceMinoritySites_card r marks (X₀.orientation marks)).trans_le h
    let pauli := nativeSourcePauliReadoutWord minority hMinor q
    let missing := Finset.univ.filter (fun i : Fin (r*r-m) => addr (.inr i) ∈ marks)
    let unusedMarked (j : ↥missing) :=
      let i := (nativeSourcePristineRetainedOrder pick hFull) (addr (.inr j.val))
      nativeSourceLowActiveKeptLabel (defects i) (path.raw i).2 0
    let free (unused : Unused) (j : {i : Fin (r*r-m) // i ∉ missing}) :=
      unused ⟨j.val,by simpa only [missing,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let completion (u : Unused) := nativeSourceComputationMarkedAnswers missing unusedMarked (free u)
    let ψ (u : Qubits m) := ∏ j : Fin m, (computationSiteLabel ((p.modes.getD j.val .computational).axis 0) false).unpadded (u j)
    let η (u : Unused) : Qubits (r*r-m) × cvqcPrivate10_Workspace P.n r → ℂ := nativeSourceGraphSpectatorKet hSize marks orientation
      (nativeSourceGraphSpectatorLabelCompletion hSize (X₀.graphLabels marks tags) (completion u)) (zeroState P.n)
    let Ref := cvqcPrivate10_GraphRef P.n r m
    let Raw := cvqcPrivate10_RawArm P.n r I
    let Src := Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × (Qubits P.n × (RSPTagVertex r × Fin 8 → Bool))) ℂ
    let Den := Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans Ref 0) ℂ
    let sourceOp (tickets : Fin m → cvqcPrivate10_Ticket) (fresh : ∀ i, NativeSourceLowFreshLabel (defects i))
        (side : Bool) (z : Raw) : Src :=
      let newRequest := rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site tickets coins)
      let newPath := path.withFreshLabels newRequest fresh
      (nativeSourceOrientationPathOperator (fun i => (newPath.retained (Fin.cast hFull.symm i) side).ideal)
        D I (fun i => (newPath.retained (Fin.cast hFull.symm i) side).marked) copied
        (cast (congrArg (fun k => Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) hFull)
          newPath.trailing.2) z).submatrix id (nativeSourceMajorityOperatorBasis P.n r)
    let E := mbqcOriginalRosterInputEquiv plans Ref
    let normalized : Src → Den := protocolNativeGraphSourceEntryCipher plans hSize majority pauli minority.card t
    let graphProver : Prover := ⟨P.n,if majority then P.conjugated.steps else P.steps⟩
    let spectator (u : Unused) := if majority then star (η u) else η u
    let R := protocolNativeOriginalGraph_geometryRoster hLayout family b suffix lam C referenceTape
    let hCols := protocolRosterPlansFromTape_columns_pos lam C boundary referenceTape
    let bell := graphProver.steps[2*N]?
    let Ax := Outcome bell
    let Row := Path graphProver (2*N+1) (mbqcPlanEdgeRounds plans)
    let End := Path graphProver (2*N+1+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum
    let A := cvqcPrivate10_OriginalSelectedRows lam C
    let _ : Fintype A := cvqcPrivate10_originalSelectedRowsFintype lam C
    let selected : A ↪ (Σ i : Fin plans.length, Fin plans[i].shape.rows) := by
      unfold plans protocolRosterPlansFromTape
      exact R.originalRosterTerminalByLeaf
    (∀ (left right : Letters → Raw → Src) (allowL allowR : Letters → Prop)
      (axisL axisR : (Fin m → Axis) → Raw → Src)
      (observe : Ax → Row → End → (A → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ)),
      protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref) (A := A) front prior V graphProver
        lam C (2*N) r decode plans hCols w priorLog selected observe →
      protocolNativeGraphOriginalRecordedObserverRepresents (Ref := Ref) (A := A) front prior V graphProver
        lam C (2*N) r decode plans hCols w priorLog selected observe →
      (∀ (tickets : Fin m → cvqcPrivate10_Ticket) (fresh : ∀ i, NativeSourceLowFreshLabel (defects i)),
        let axes (j : Fin m) := (p.modes.getD j.val .computational).axis (bitsEquivFin 2 (tickets j).1.1)
        axisL axes = sourceOp tickets fresh false ∧ axisR axes = sourceOp tickets fresh true) →
      (∀ book : MBQCOriginalRosterKeys plans 0,
        let key := mbqcOriginalRosterInputKeysEquiv plans book
        let axes (j : Fin m) := (nativeSourceComputationKeyAxisReply (mode j) (key j)).1
        let guard := (fun j : ↥active => (nativeSourceComputationKeyAxisReply (mode j.val) (key j.val)).2) = word
        (allowL (describe book) ↔ guard) ∧ (allowR (describe book) ↔ guard) ∧
          (∀ z, left (describe book) z = if guard then axisL axes z else 0) ∧
          ∀ z, right (describe book) z = if guard then axisR axes z else 0) →
      (∀ o : O,
        let read (s : cvqcPrivate10_Seed m) (u : Unused) : ℂ :=
          let c := originalRSPGraphSeedTickets mode s.1
          protocolNativeGraphSourcePauliOnSeed front prior V P lam C (2*N) bits decode o plans hSize
            (X c u) marks tags (other c u) (tail c u) small (zeroState P.n) majority q (w s) (log s)
        (Fintype.card Unused : ℂ)⁻¹ • (∑ u : Unused, (Fintype.card (cvqcPrivate10_Seed m) : ℂ)⁻¹ • ∑ s : cvqcPrivate10_Seed m,
          if (fun j : ↥active => (nativeSourceComputationKeyAxisReply (mode j.val) (s.1 j.val)).2) = word then read s u else 0) =
        (Fintype.card Unused : ℂ)⁻¹ • (∑ u : Unused,
          protocolNativeGraphOriginalRecordedOutput (A := A) front graphProver x (2*N) cap r plans hCols priorLog E ψ ψ
            (Matrix.replicateCol Unit (spectator u)) (1 : Matrix Ref Ref ℂ)
            (mbqcOriginalGraphMarkedEmbedding plans equator) (mbqcOriginalGraphMarkedEmbedding plans comp)
            (mbqcOriginalGraphMarkedEmbedding plans equator) (mbqcOriginalGraphMarkedEmbedding plans comp)
            (fun ν z => normalized (left ν z)) (fun ν z => normalized (right ν z)) selected allowL allowR observe o)) → Result) → Result

/-- Read an authenticated original source seed mean on the actual
paired graph records. Both original source rectangles and the selected
reader are common to all unused pristine replies and output coordinates. -/
theorem protocolNativePristineAuthenticatedSeedMean_recordedCell {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config source geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hCap : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O) (referenceTape : Str)
    {t : ℕ} (q : Fin t → Fin 4) {Result : Prop} :
    ProtocolNativePristineSeedReadoutRecorded (S := S) (b := b) (front := front) (prior := prior) (V := V)
      (suffix := suffix) (family := family) hLayout P lam C decode referenceTape q Result := by
  unfold ProtocolNativePristineSeedReadoutRecorded
  intro x boundary plans p hPublic r inst K hK N bits m cap after
    marks tags copied setupCoins cipher coins pick windows defects path hSlot hFull hMarked hRequest
    hSize hFit site mode addr active Unused word unused request answer refill
    hKeep small hKeepBase input hInput I X other tail majority priorLog log w hFamily
    D marked equator comp Letters describe
    X₀ orientation minority hMinor pauli missing unusedMarked free completion ψ η Ref Raw Src Den sourceOp E normalized graphProver spectator
    R hCols bell Ax Row End A instA selected hContinue
  let _ : NeZero r := inst
  have hD (j : Fin (r*r)) : j ∈ D ↔ (defects (Fin.cast hFull.symm j)).isSome = true := by
    rw [hMarked,Finset.mem_map_equiv]
    rfl
  have hMarks : marked = active := nativeSourceGraphActiveMarked_eq plans hSize marks
  let word' (j : ↥marked) := word ⟨j.val,hMarks ▸ j.property⟩
  have hGuard (key : Fin m → Key) :
      ((fun j : ↥marked => (nativeSourceComputationKeyAxisReply (mode j.val) (key j.val)).2) = word') ↔
      ((fun j : ↥active => (nativeSourceComputationKeyAxisReply (mode j.val) (key j.val)).2) = word) := by
    constructor <;> intro h <;> funext j
    · exact congrFun h ⟨j.val,hMarks.symm ▸ j.property⟩
    · exact congrFun h ⟨j.val,hMarks ▸ j.property⟩
  have hArms := @protocolNativeGraphSourcePauliOnSeed_physicalFactors O _ _ S p.security p.depth p.bits N r t inst
    front prior V P lam C (2*N) bits decode plans p.calibration p.defect p.modes hK coins marks tags copied (zeroState P.n) majority q
  have hArms := hArms path hSlot hFull hD hRequest word' hKeepBase
    (fun key u => hKeep (originalRSPGraphSeedTickets mode key) u) small w log
  let L : Letters → Raw → Src := hArms.choose
  have hRest := hArms.choose_spec
  let Q : Letters → Raw → Src := hRest.choose
  have hRest := hRest.choose_spec
  let allowL : Letters → Prop := hRest.choose
  have hRest := hRest.choose_spec
  let allowR : Letters → Prop := hRest.choose
  have hRest := hRest.choose_spec
  let axisL : (Fin m → Axis) → Raw → Src := hRest.choose
  have hRest := hRest.choose_spec
  let axisR : (Fin m → Axis) → Raw → Src := hRest.choose
  have hFacts := hRest.choose_spec
  have hCoeff := hFacts.1
  have hAxis := hFacts.2.1
  have hRead := hFacts.2.2
  have hRecords := protocolNativeGraphSourcePauliSeedReadout_originalRecords_onRoster (Ref := Ref)
    hFront hAuth hLayout hRun hFour hCCZ hTarget hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior
    graphProver lam C referenceTape priorLog decode R hCols w log hFamily
  let observe := hRecords.choose
  have hSupported := hRecords.choose_spec.1
  have hRepresents := hRecords.choose_spec.2.1
  refine hContinue L Q allowL allowR axisL axisR observe hSupported hRepresents hAxis ?_ ?_
  · intro book key axes guard
    let oldGuard := (fun j : ↥marked => (nativeSourceComputationKeyAxisReply (mode j.val) (key j.val)).2) = word'
    have hBook := hCoeff book
    have hL : allowL (describe book) ↔ oldGuard := hBook.1
    have hR : allowR (describe book) ↔ oldGuard := hBook.2.1
    have hFL (z : Raw) : L (describe book) z = if oldGuard then axisL axes z else 0 := hBook.2.2.1 z
    have hFR (z : Raw) : Q (describe book) z = if oldGuard then axisR axes z else 0 := hBook.2.2.2 z
    have hg : oldGuard ↔ guard := hGuard key
    exact ⟨hL.trans hg,hR.trans hg,
      fun z => (hFL z).trans (if_congr hg rfl rfl),fun z => (hFR z).trans (if_congr hg rfl rfl)⟩
  · intro o read
    let allow (s : cvqcPrivate10_Seed m) := (fun j : ↥active => (nativeSourceComputationKeyAxisReply (mode j.val) (s.1 j.val)).2) = word
    apply congrArg ((Fintype.card Unused : ℂ)⁻¹ • ·)
    refine Finset.sum_congr rfl fun u _ => ?_
    let EKey := mbqcOriginalRosterInputKeysEquiv plans
    let oldGuard (key : Fin m → Key) :=
      (fun j : ↥marked => (nativeSourceComputationKeyAxisReply (mode j.val) (key j.val)).2) = word'
    have hKey (s : cvqcPrivate10_Seed m) : oldGuard (EKey (EKey.symm s.1)) ↔ allow s :=
      (Iff.of_eq (congrArg oldGuard (EKey.apply_symm_apply s.1))).trans (hGuard s.1)
    have hL (s : cvqcPrivate10_Seed m) : allowL (describe (EKey.symm s.1)) ↔ allow s := by
      have h : allowL (describe (EKey.symm s.1)) ↔ oldGuard (EKey (EKey.symm s.1)) := (hCoeff (EKey.symm s.1)).1
      exact h.trans (hKey s)
    have hR (s : cvqcPrivate10_Seed m) : allowR (describe (EKey.symm s.1)) ↔ allow s := by
      have h : allowR (describe (EKey.symm s.1)) ↔ oldGuard (EKey (EKey.symm s.1)) := (hCoeff (EKey.symm s.1)).2.1
      exact h.trans (hKey s)
    have hAt := hRecords.choose_spec.2.2 (I := Raw) E ψ (spectator u)
      (mbqcOriginalGraphMarkedEmbedding plans equator) (mbqcOriginalGraphMarkedEmbedding plans comp)
      (mbqcOriginalGraphMarkedEmbedding plans equator) (mbqcOriginalGraphMarkedEmbedding plans comp)
      (fun ν z => normalized (L ν z)) (fun ν z => normalized (Q ν z)) allow allowL allowR hL hR
    refine Eq.trans ?_ (congrFun hAt o)
    simp only [Pi.smul_apply,Finset.sum_apply,ite_apply,Pi.zero_apply]
    apply congrArg ((Fintype.card (cvqcPrivate10_Seed m) : ℂ)⁻¹ • ·)
    refine Finset.sum_congr rfl fun seed _ => ?_
    let label := describe (EKey.symm seed.1)
    let result := protocolNativeGraphSourcePauliSeedReadout front prior V graphProver lam C (2*N) bits r
      decode o plans (w seed) (log seed) E ψ (spectator u) (fun z => normalized (L label z)) (fun z => normalized (Q label z))
    change (if allow seed then read seed u else 0) = if allow seed then result else 0
    by_cases h : allow seed
    · have hSource : read seed u = result := hRead seed u o ((hGuard seed.1).mpr h)
      simp only [if_pos h,hSource]
    · simp only [if_neg h]

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineRecordedSchedule


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 13000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord Distillation RSPMBQCSharedReplay
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolNativeGraphSourcePauliOnSeed
  protocolNativeGraphSourcePauliSeedReadout protocolNativeGraphSourcePhysicalPauliReadout
  protocolPreparationFrontSetup protocolNativeTargetCutOutput originalGraphSeedHistory
  NativeFixedTranscript.Path commonInput preparationRosterPlans protocolPreparationJobs
  protocolNativeOriginalGraph_geometryRoster

private abbrev cvqcPrivate11_Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev cvqcPrivate11_Seed (m : ℕ) := (Fin m → Key) × Qubits m
private abbrev cvqcPrivate11_Workspace (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev cvqcPrivate11_GraphRef (n r m : ℕ) := Qubits (r*r-m) × cvqcPrivate11_Workspace n r
private abbrev cvqcPrivate11_RawArm (n r : ℕ) (I : Fin (r*r) → Type) :=
  (∀ i : Fin (r*r), Qubits 9 ⊕ (I i × Qubits 9)) ×
    ({j : Fin (nativeSourceWidth n (r*r)) // j ∉ Set.range (nativeSourceLiveCore n (r*r))} → Bool)

private abbrev cvqcPrivate11_OriginalSelectedRows (lam : ℕ) (C : TargetCircuit) :=
  let μ : ℕ := protocolScale lam C.encode.length
  let v : ℕ := Nat.clog 3 (μ^3)
  let d : ℕ := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let jobs := protocolPreparationJobs lam C
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)

@[instance_reducible] private noncomputable def cvqcPrivate11_originalSelectedRowsFintype (lam : ℕ) (C : TargetCircuit) :
    Fintype (cvqcPrivate11_OriginalSelectedRows lam C) := by
  unfold cvqcPrivate11_OriginalSelectedRows
  infer_instance

/-- The recorded physical continuation in a named original
source setup and its proved common retained schedule. -/
def ProtocolNativePristineSeedReadoutOnSchedule {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix offset geometry physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O) (referenceTape : Str)
    {t : ℕ} (q : Fin t → Fin 4) (Result : Prop) : Prop :=
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let setup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    ∀ (p : RSPPublicSetup) (hp : p = setup),
    let hPublic : p.Valid := hp.symm ▸ protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
    let r := p.side
    let _ : NeZero r := ⟨hPublic.2.2.2.1.ne'⟩
    let K := p.modes.length
    let hK : K = r*r := hPublic.2.2.2.2
    let N := rspAttemptCount p.calibration K p.defect
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let cap := V.msgBound x
    let after := referenceTape.drop boundary
    ∀ (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (copied : Fin (r*r) → Bool) (setup : Fin N → RSPAttemptSetupCoins p.bits)
      (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth),
    let coins := rspSourceSectionCoins setup cipher
    ∀ (pick : ℕ → Bool) (hPick : rspIndexedChoice p.calibration K p.defect coins = pick),
    let windows := rspSourceKeepWindows pick (r*r) N
    ∀ {defects : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S p.security p.depth windows defects)
      (hSlot : m ≤ windows.before.length) (hFull : windows.before.length = r*r)
      (hMarked : ∀ i, (defects i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks),
    ∀ (hRequested : path.request = rspIndexedRequest p.calibration p.defect p.modes coins),
    let hSize : m ≤ r*r := hSlot.trans hFull.le
    let hFit : m ≤ (rspKeptIndices pick (r*r) N).length :=
      hSlot.trans (by rw [← (rspSourceKeepWindows_spec pick (r*r) N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick (r*r) N m hFit
    let mode (j : Fin m) := decide (p.modes.getD j.val .computational = .computational)
    let addr := nativeSourceGraphPrefixAddresses hSize
    let active := Finset.univ.filter (fun i : Fin m => addr (.inl i) ∈ marks)
    let Unused := {j : Fin (r*r-m) // addr (.inr j) ∉ marks} → Bool
    let word (j : ↥active) := nativeSourceLowActiveKeptLabel (defects (j.val.castLE hSlot))
      (path.raw (j.val.castLE hSlot)).2 0
    let unused (u : Unused) (i : Fin windows.before.length) :=
      nativeSourceGraphUnusedReply hSize marks u ((rspTagVertexOrder r).symm (Fin.cast hFull i))
    let request (c : Fin m → cvqcPrivate11_Ticket) := rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site c coins)
    let answer (c : Fin m → cvqcPrivate11_Ticket) (u : Unused) (i : Fin windows.before.length) :=
      if hi : i.val < m then (c ⟨i.val,hi⟩).1.2 else unused u i
    let refill (c : Fin m → cvqcPrivate11_Ticket) (u : Unused) := path.withFreshLabels (request c) (path.computationReplies (answer c u))
    let hKeep : ∀ c u, r*r ≤ ((refill c u).log (r*r)).retained.length := by
      intro c u
      have hRequested : sourceRequestPrepares (refill c u).request = pick :=
        (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes (originalGraphReticketCoins site c coins)).trans hPick
      have hSchedule : windows.before.map Prod.snd =
          rspKeptIndices (sourceRequestPrepares (refill c u).request) (r*r) N := by
        rw [hRequested]
        exact (rspSourceKeepWindows_spec pick (r*r) N).1
      exact (((refill c u).retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule).trans hFull).ge
    ∀ (small : tagMinority marks (nativeSourceCopiedOrientation marks copied) ≤ t)
      (hKeepBase : r*r ≤ (path.log (r*r)).retained.length),
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S p.security p.depth (nativeOriginalRetainedStep P windows false i.val)
    let X (c : Fin m → cvqcPrivate11_Ticket) (u : Unused) : NativeSourceOrientationHistory S p.security p.depth P.n r I :=
      {(refill c u).orientationHistory (r := r) hFull (hKeep c u) input hInput false with copied := copied}
    let other (c : Fin m → cvqcPrivate11_Ticket) (u : Unused) (i : Fin (r*r)) :=
      ((refill c u).retained (Fin.cast hFull.symm i) true).marked
    let tail (c : Fin m → cvqcPrivate11_Ticket) (u : Unused) := cast (congrArg (fun k => Matrix
        (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) hFull) (refill c u).trailing.2
    let majority := nativeSourceMajority r marks (nativeSourceCopiedOrientation marks copied)
    let priorLog := (path.log K).withCheckedTags r marks tags
    ∀ (log : cvqcPrivate11_Seed m → RSPAttemptLog) (w : cvqcPrivate11_Seed m → Str × Transcript),
    (∀ seed, ProtocolSourceLogRealized S p cap ((w seed).1.drop bits) (log seed) (w seed) ∧
      (w seed).1.drop boundary = after ∧ protocolRosterPlansFromTape lam C boundary (w seed).1 = plans ∧
      originalRSPGraphSeed plans (log seed) (w seed).1 bits = seed ∧ K ≤ (log seed).retained.length ∧
      rspAttemptChecks p.calibration p.defect K (log seed) = true ∧
      rspVerifierTagMessage r (log seed) = rspVerifierTagMessage r priorLog ∧
      ∀ raw, rspTagReplyAccepted r (log seed) raw = rspTagReplyAccepted r priorLog raw) →
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let marked := mbqcOriginalActiveMarkedSlots plans hSize D
    let equator := marked.filter fun j => mode j = false
    let comp := marked.filter fun j => mode j = true
    let Letters : Type := (Fin equator.card → ZMod 8) × (Fin comp.card → ZMod 2)
    let describe := mbqcOriginalRosterSourceDescriptions (mbqcOriginalGraphMarkedEmbedding plans equator)
      (mbqcOriginalGraphMarkedEmbedding plans comp)
    let X₀ : NativeSourceOrientationHistory S p.security p.depth P.n r I :=
      {path.orientationHistory (r := r) hFull hKeepBase input hInput false with copied := copied}
    let orientation := if majority then X₀.graphBankOrientation marks true else X₀.orientation marks
    let minority := nativeSourceMinoritySites r marks orientation
    let hMinor : minority.card ≤ t := by
      have h : tagMinority marks (X₀.orientation marks) ≤ t := small
      unfold minority orientation
      split
      · exact (nativeSourceMinoritySites_card r marks (X₀.graphBankOrientation marks true)).trans_le
          ((X₀.graphBankOrientation_minority marks true).trans_le h)
      · exact (nativeSourceMinoritySites_card r marks (X₀.orientation marks)).trans_le h
    let pauli := nativeSourcePauliReadoutWord minority hMinor q
    let missing := Finset.univ.filter (fun i : Fin (r*r-m) => addr (.inr i) ∈ marks)
    let unusedMarked (j : ↥missing) :=
      let i := (nativeSourcePristineRetainedOrder pick hFull) (addr (.inr j.val))
      nativeSourceLowActiveKeptLabel (defects i) (path.raw i).2 0
    let free (unused : Unused) (j : {i : Fin (r*r-m) // i ∉ missing}) :=
      unused ⟨j.val,by simpa only [missing,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let completion (u : Unused) := nativeSourceComputationMarkedAnswers missing unusedMarked (free u)
    let ψ (u : Qubits m) := ∏ j : Fin m, (computationSiteLabel ((p.modes.getD j.val .computational).axis 0) false).unpadded (u j)
    let η (u : Unused) : Qubits (r*r-m) × cvqcPrivate11_Workspace P.n r → ℂ := nativeSourceGraphSpectatorKet hSize marks orientation
      (nativeSourceGraphSpectatorLabelCompletion hSize (X₀.graphLabels marks tags) (completion u)) (zeroState P.n)
    let Ref := cvqcPrivate11_GraphRef P.n r m
    let Raw := cvqcPrivate11_RawArm P.n r I
    let Src := Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × (Qubits P.n × (RSPTagVertex r × Fin 8 → Bool))) ℂ
    let Den := Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans Ref 0) ℂ
    let sourceOp (tickets : Fin m → cvqcPrivate11_Ticket) (fresh : ∀ i, NativeSourceLowFreshLabel (defects i))
        (side : Bool) (z : Raw) : Src :=
      let newRequest := rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site tickets coins)
      let newPath := path.withFreshLabels newRequest fresh
      (nativeSourceOrientationPathOperator (fun i => (newPath.retained (Fin.cast hFull.symm i) side).ideal)
        D I (fun i => (newPath.retained (Fin.cast hFull.symm i) side).marked) copied
        (cast (congrArg (fun k => Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) hFull)
          newPath.trailing.2) z).submatrix id (nativeSourceMajorityOperatorBasis P.n r)
    let E := mbqcOriginalRosterInputEquiv plans Ref
    let normalized : Src → Den := protocolNativeGraphSourceEntryCipher plans hSize majority pauli minority.card t
    let graphProver : Prover := ⟨P.n,if majority then P.conjugated.steps else P.steps⟩
    let spectator (u : Unused) := if majority then star (η u) else η u
    let R := protocolNativeOriginalGraph_geometryRoster hLayout family b suffix lam C referenceTape
    let hCols := protocolRosterPlansFromTape_columns_pos lam C boundary referenceTape
    let bell := graphProver.steps[2*N]?
    let Ax := Outcome bell
    let Row := Path graphProver (2*N+1) (mbqcPlanEdgeRounds plans)
    let End := Path graphProver (2*N+1+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum
    let A := cvqcPrivate11_OriginalSelectedRows lam C
    let _ : Fintype A := cvqcPrivate11_originalSelectedRowsFintype lam C
    let selected : A ↪ (Σ i : Fin plans.length, Fin plans[i].shape.rows) := by
      unfold plans protocolRosterPlansFromTape
      exact R.originalRosterTerminalByLeaf
    (∀ (left right : Letters → Raw → Src) (allowL allowR : Letters → Prop)
      (axisL axisR : (Fin m → Axis) → Raw → Src)
      (observe : Ax → Row → End → (A → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ)),
      protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref) (A := A) front prior V graphProver
        lam C (2*N) r decode plans hCols w priorLog selected observe →
      protocolNativeGraphOriginalRecordedObserverRepresents (Ref := Ref) (A := A) front prior V graphProver
        lam C (2*N) r decode plans hCols w priorLog selected observe →
      (∀ (tickets : Fin m → cvqcPrivate11_Ticket) (fresh : ∀ i, NativeSourceLowFreshLabel (defects i)),
        let axes (j : Fin m) := (p.modes.getD j.val .computational).axis (bitsEquivFin 2 (tickets j).1.1)
        axisL axes = sourceOp tickets fresh false ∧ axisR axes = sourceOp tickets fresh true) →
      (∀ book : MBQCOriginalRosterKeys plans 0,
        let key := mbqcOriginalRosterInputKeysEquiv plans book
        let axes (j : Fin m) := (nativeSourceComputationKeyAxisReply (mode j) (key j)).1
        let guard := (fun j : ↥active => (nativeSourceComputationKeyAxisReply (mode j.val) (key j.val)).2) = word
        (allowL (describe book) ↔ guard) ∧ (allowR (describe book) ↔ guard) ∧
          (∀ z, left (describe book) z = if guard then axisL axes z else 0) ∧
          ∀ z, right (describe book) z = if guard then axisR axes z else 0) →
      (∀ o : O,
        let read (s : cvqcPrivate11_Seed m) (u : Unused) : ℂ :=
          let c := originalRSPGraphSeedTickets mode s.1
          protocolNativeGraphSourcePauliOnSeed front prior V P lam C (2*N) bits decode o plans hSize
            (X c u) marks tags (other c u) (tail c u) small (zeroState P.n) majority q (w s) (log s)
        (Fintype.card Unused : ℂ)⁻¹ • (∑ u : Unused, (Fintype.card (cvqcPrivate11_Seed m) : ℂ)⁻¹ • ∑ s : cvqcPrivate11_Seed m,
          if (fun j : ↥active => (nativeSourceComputationKeyAxisReply (mode j.val) (s.1 j.val)).2) = word then read s u else 0) =
        (Fintype.card Unused : ℂ)⁻¹ • (∑ u : Unused,
          protocolNativeGraphOriginalRecordedOutput (A := A) front graphProver x (2*N) cap r plans hCols priorLog E ψ ψ
            (Matrix.replicateCol Unit (spectator u)) (1 : Matrix Ref Ref ℂ)
            (mbqcOriginalGraphMarkedEmbedding plans equator) (mbqcOriginalGraphMarkedEmbedding plans comp)
            (mbqcOriginalGraphMarkedEmbedding plans equator) (mbqcOriginalGraphMarkedEmbedding plans comp)
            (fun ν z => normalized (left ν z)) (fun ν z => normalized (right ν z)) selected allowL allowR observe o)) → Result) → Result

/-- Transport the exact original recorded graph replay to its
canonical retained schedule without changing any physical records. -/
theorem protocolNativePristineAuthenticatedSeedMean_recordedOnSchedule {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config source geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hCap : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O) (referenceTape : Str)
    {t : ℕ} (q : Fin t → Fin 4) {Result : Prop} :
    ProtocolNativePristineSeedReadoutOnSchedule (S := S) (b := b) (front := front) (prior := prior) (V := V)
      (suffix := suffix) (family := family) hLayout P lam C decode referenceTape q Result := by
  unfold ProtocolNativePristineSeedReadoutOnSchedule
  intro x boundary plans setup' p hp hPublic r inst K hK N bits m cap after
    marks tags copied setupCoins cipher coins pick hPick
  subst pick
  subst p
  have hExact := @protocolNativePristineAuthenticatedSeedMean_recordedCell O _ _ S b front beforeCCZ prior V Pprep
    suffix setup offset config source geometry physicalBase bank retained family split tracks hFront hAuth hLayout hRun hFour hCCZ
    hTarget hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior P lam C decode referenceTape t q Result
  unfold ProtocolNativePristineSeedReadoutRecorded at hExact
  have hMarks := hExact marks
  have hTags := hMarks tags
  have hCopied := hTags copied
  have hSetup := hCopied setupCoins
  exact fun {defects} => @hSetup cipher defects

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphSourceBell


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open MarkedSourcePrepass
open scoped Classical

/-- On the same canonical raw path, changing the actual original
roster's mode table preserves the score and the entire checked Bell
record. The computation reticketing never changes a tag axis. -/
theorem originalRankedModeRequest_checkedBell {S : QFHEScheme} {κ L bits N r : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (left right : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (hLen : left.length = right.length) :
    let pick := rspIndexedChoice calibration left.length defect coins
    let windows := rspSourceKeepWindows pick (r*r) N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (p : NativeSourceLowFixedPath P S κ L windows family) (_hFull : windows.before.length = r*r)
      (_hRequest : p.request = rspIndexedRequest calibration defect left coins)
      (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel),
    let q := {p with request := rspIndexedRequest calibration defect right coins}
    let leftLog := (p.log (r*r)).withCheckedTags r marks tags
    let rightLog := (q.log (r*r)).withCheckedTags r marks tags
    rspAttemptChecks calibration defect (r*r) rightLog = rspAttemptChecks calibration defect (r*r) leftLog ∧
      rspVerifierTagMessage r rightLog = rspVerifierTagMessage r leftLog ∧
      rspTagPrivateLabel r rightLog = rspTagPrivateLabel r leftLog ∧
      ∀ raw, rspTagReplyAccepted r rightLog raw = rspTagReplyAccepted r leftLog raw := by
  intro pick windows family p hFull hRequest marks tags q leftLog rightLog
  let request := rspIndexedRequest calibration defect right coins
  let E := nativeSourceLowWindowLabelsSplit P S κ L windows p.reference family
  let fresh := (E p.raw).2
  have hReplay : p.withFreshLabels request fresh = q := by
    have h : E.symm ((E p.raw).1,fresh) = p.raw := E.symm_apply_apply _
    change {p with request := request, raw := E.symm ((E p.raw).1,fresh)} = q
    rw [h]
  have hPickL : sourceRequestPrepares p.request = pick := by
    rw [hRequest]
    exact nativeSourceIndexedRequest_prepares calibration defect left coins
  have hPickR : sourceRequestPrepares request = pick := by
    refine (nativeSourceIndexedRequest_prepares calibration defect right coins).trans ?_
    exact congrArg (fun k => rspIndexedChoice calibration k defect coins) hLen.symm
  have hSchedule := rspSourceKeepWindows_spec pick (r*r) N
  have hKeep : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N := by
    rw [hPickL]
    exact hSchedule.1
  have hTest (i : ℕ) (h : sourceRequestPrepares p.request i = false) : p.request i = request i := by
    rw [hRequest]
    apply rspIndexedRequest_eq_of_clockAxis calibration defect left right coins coins i hLen (fun _ => rfl) rfl rfl
    exact fun hi => (Bool.false_ne_true (((congrFun hPickL i).symm.trans h).symm.trans hi)).elim
  have hAxes (i : Fin windows.before.length) (j : Fin 8) :
      sourceRequestAxes (request (windows.before.get i).2) j.succ = sourceRequestAxes (p.request (windows.before.get i).2) j.succ := by
    rw [hRequest]
    unfold request rspIndexedRequest rspAttemptRequestAtCount
    rw [hLen]
    split <;> rfl
  have hPublic := p.withFreshLabels_score_bellQuestion_of_requests calibration defect (r*r) N r
    hSchedule.2 hKeep request fresh (hPickL.trans hPickR.symm) hTest
  have hPrivate := p.withFreshLabels_tagLabels_of_requests hFull hSchedule.2 hKeep request fresh (hPickL.trans hPickR.symm)
    hAxes marks tags (fun i j => by rw [hReplay])
  simp only [hReplay] at hPublic hPrivate
  refine ⟨?_,?_,hPrivate,?_⟩
  · simpa only [rightLog,leftLog,RSPAttemptLog.withCheckedTags_score] using hPublic.1
  · simpa only [rightLog,leftLog,RSPAttemptLog.withCheckedTags_question] using hPublic.2
  · intro raw
    unfold rspTagReplyAccepted
    rw [hPrivate]

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphSourceCoefficient


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement MarkedSourcePrepass
open scoped Classical Matrix

private abbrev cvqcPrivate13_Density (n k : ℕ) := Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ

/-- The canonical first-reply guard and the actual oriented source
coefficient agree at every long key on the original marked mode
profile. The same original Kraus coordinate and retired source word
are read on both rosters. -/
theorem originalRankedModeProfile_guardedCoefficient {S : QFHEScheme} {κ L bits N m r : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (left right : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (hLen : left.length = right.length)
    (hTail : left.drop m = right.drop m) :
    let pick := rspIndexedChoice calibration left.length defect coins
    let windows := rspSourceKeepWindows pick left.length N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S κ L windows family) (hSlots : m ≤ windows.before.length)
      (hFull : windows.before.length = r*r) (D : Finset (Fin (r*r)))
      (_hD : ∀ i : Fin (r*r), i ∈ D ↔ (family (Fin.cast hFull.symm i)).isSome = true)
      (_hProfile : originalGraphMarkedModeProfile D left = originalGraphMarkedModeProfile D right),
    let hFit : m ≤ (rspKeptIndices pick left.length N).length :=
      hSlots.trans (by rw [← (rspSourceKeepWindows_spec pick left.length N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick left.length N m hFit
    ∀ (key : Fin m → MBQCPadWord.Key) (decoded : Fin m → Bool)
      (freshL freshR : ∀ i, NativeSourceLowFreshLabel (family i)) (copied : Fin (r*r) → Bool) (side : Bool),
    let mode (book : List RSPComputationMode) (j : Fin m) := decide (book.getD j.val .computational = .computational)
    let active (j : Fin m) := (family (j.castLE hSlots)).isSome = true
    let ticket (book : List RSPComputationMode) := originalRSPGraphSeedTickets (mode book) key
    let guard (book : List RSPComputationMode) := ∀ j, active j → (ticket book j).1.2 = decoded j
    let fill (book : List RSPComputationMode) (fresh : ∀ i, NativeSourceLowFreshLabel (family i)) :=
      path.withFreshLabels (rspIndexedRequest calibration defect book (originalGraphReticketCoins site (ticket book) coins)) fresh
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    let op (p : NativeSourceLowFixedPath P S κ L windows family) :=
      nativeSourceOrientationPathOperator (fun i => (p.retained (Fin.cast hFull.symm i) side).ideal)
        D I (fun i => (p.retained (Fin.cast hFull.symm i) side).marked) copied (cast (congrArg (cvqcPrivate13_Density P.n) hFull) p.trailing.2)
    (guard left ↔ guard right) ∧
    ∀ z, (if guard left then (op (fill left freshL) z).submatrix id (nativeSourceMajorityOperatorBasis P.n r) else 0) =
      (if guard right then (op (fill right freshR) z).submatrix id (nativeSourceMajorityOperatorBasis P.n r) else 0) := by
  intro pick windows family path hSlots hFull D hD hProfile hFit site key decoded freshL freshR copied side
    mode active ticket guard fill I op
  have hMode (j : Fin m) (hj : active j) : left.getD j.val .computational = right.getD j.val .computational := by
    let i := Fin.cast hFull (j.castLE hSlots)
    have hIndex : Fin.cast hFull.symm i = j.castLE hSlots := Fin.ext rfl
    have hi : i ∈ D := (hD i).mpr (hIndex.symm ▸ hj)
    exact originalGraphMarkedModeProfile_mode_eq D left right hProfile i hi
  have hCoeff := reticketGraphRoster_guardedCoefficient (N := N) (m := m) P calibration defect left right coins hLen hTail
    path hSlots hFull D hD key key freshL freshR copied side decoded hMode (fun _ _ => rfl)
  refine ⟨hCoeff.1,?_⟩
  intro z
  have h := congrFun hCoeff.2 z
  by_cases hGuard : guard left
  · have hRight := hCoeff.1.mp hGuard
    change (if guard left then op (fill left freshL) else 0) z = (if guard right then op (fill right freshR) else 0) z at h
    rw [if_pos hGuard,if_pos hRight] at h
    exact (if_pos hGuard).trans ((congrArg (fun U => U.submatrix id (nativeSourceMajorityOperatorBasis P.n r)) h).trans (if_pos hRight).symm)
  · have hRight : ¬ guard right := fun hr => hGuard (hCoeff.1.mpr hr)
    rw [if_neg hGuard,if_neg hRight]

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphCanonicalCoefficient


set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 12300
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel MBQCPadWord
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate14_Density (n k : ℕ) := Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ
private abbrev cvqcPrivate14_Ref (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev cvqcPrivate14_Source (P : Prover) (r : ℕ) [NeZero r] := Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × cvqcPrivate14_Ref P.n r) ℂ
private abbrev cvqcPrivate14_Raw (P : Prover) (r : ℕ) (I : Fin (r*r) → Type) :=
  (∀ i : Fin (r*r), Qubits 9 ⊕ (I i × Qubits 9)) ×
    ({j : Fin (nativeSourceWidth P.n (r*r)) // j ∉ Set.range (nativeSourceLiveCore P.n (r*r))} → Bool)

/-- The exact guarded source comparison on a shared original retained schedule. -/
def OriginalCanonicalGraphCoefficientAgreement {S : QFHEScheme} {κ L bits N m r : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (left right : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (pick : ℕ → Bool) (schedule : ℕ) : Prop :=
    let windows := rspSourceKeepWindows pick schedule N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S κ L windows family) (hSlots : m ≤ windows.before.length)
      (hFull : windows.before.length = r*r) (D : Finset (Fin (r*r)))
      (_hD : ∀ i : Fin (r*r), i ∈ D ↔ (family (Fin.cast hFull.symm i)).isSome = true)
      (_hProfile : originalGraphMarkedModeProfile D left = originalGraphMarkedModeProfile D right),
    let hFit : m ≤ (rspKeptIndices pick schedule N).length :=
      hSlots.trans (by rw [← (rspSourceKeepWindows_spec pick schedule N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick schedule N m hFit
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    ∀ (active : Finset (Fin m)) (_hActive : ∀ i, i ∈ active ↔ (family (i.castLE hSlots)).isSome = true)
      (decoded : ↥active → Bool) (freshL freshR : ∀ i, NativeSourceLowFreshLabel (family i))
      (copied : Fin (r*r) → Bool) (side : Bool),
    let mode (book : List RSPComputationMode) (j : Fin m) := decide (book.getD j.val .computational = .computational)
    let ticket (book : List RSPComputationMode) (key : Fin m → Key) := originalRSPGraphSeedTickets (mode book) key
    let pass (book : List RSPComputationMode) (key : Fin m → Key) := ∀ j : ↥active, (ticket book key j.val).1.2 = decoded j
    let fill (book : List RSPComputationMode) (key : Fin m → Key) (fresh : ∀ i, NativeSourceLowFreshLabel (family i)) :=
      path.withFreshLabels (rspIndexedRequest calibration defect book (originalGraphReticketCoins site (ticket book key) coins)) fresh
    let op (p : NativeSourceLowFixedPath P S κ L windows family) (z : cvqcPrivate14_Raw P r I) : cvqcPrivate14_Source P r :=
      let matrix := nativeSourceOrientationPathOperator (fun i => (p.retained (Fin.cast hFull.symm i) side).ideal)
        D I (fun i => (p.retained (Fin.cast hFull.symm i) side).marked) copied (cast (congrArg (cvqcPrivate14_Density P.n) hFull) p.trailing.2) z
      matrix.submatrix id (nativeSourceMajorityOperatorBasis P.n r)
    ∀ (K L : (Fin m → Key) → cvqcPrivate14_Raw P r I → cvqcPrivate14_Source P r),
    (∀ key z, K key z = if pass left key then op (fill left key freshL) z else 0) →
    (∀ key z, L key z = if pass right key then op (fill right key freshR) z else 0) →
    ∀ key, (pass left key ↔ pass right key) ∧ ∀ z, K key z = L key z

/-- At the two actual original roster decoders, the canonical long-key
source coefficients give the same guarded physical matrix. The
reticketing keeps the raw record, the score and the source Kraus word. -/
theorem originalCanonicalGraphCoefficient_agrees {S : QFHEScheme} {κ L bits N m r : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (left right : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (hLen : left.length = right.length)
    (hTail : left.drop m = right.drop m) :
    OriginalCanonicalGraphCoefficientAgreement (N := N) (m := m) (r := r) P calibration defect left right coins
      (rspIndexedChoice calibration left.length defect coins) left.length := by
  unfold OriginalCanonicalGraphCoefficientAgreement
  intro windows family path hSlots hFull D hD hProfile hFit site I active hActive decoded freshL freshR copied side
    mode ticket pass fill op K L hK hL key
  let answer (i : Fin m) := if h : i ∈ active then decoded ⟨i,h⟩ else false
  let originalPass (book : List RSPComputationMode) := ∀ i : Fin m,
    (family (i.castLE hSlots)).isSome = true → (ticket book key i).1.2 = answer i
  have hGuard (book : List RSPComputationMode) : pass book key ↔ originalPass book := by
    constructor
    · intro h i hi
      have ha := (hActive i).mpr hi
      simpa only [answer,dif_pos ha] using h ⟨i,ha⟩
    · intro h i
      simpa only [answer,dif_pos i.property] using h i.val ((hActive i.val).mp i.property)
  have h := NativeSourceLowFixedPath.originalRankedModeProfile_guardedCoefficient (N := N) (m := m)
    P calibration defect left right coins hLen hTail path hSlots hFull D hD hProfile key answer freshL freshR copied side
  have hPass : originalPass left ↔ originalPass right := h.1
  refine ⟨(hGuard left).trans (hPass.trans (hGuard right).symm),?_⟩
  intro z
  rw [hK,hL]
  have hCell := h.2 z
  change (if originalPass left then op (fill left key freshL) z else 0) =
    (if originalPass right then op (fill right key freshR) z else 0) at hCell
  exact (if_congr (hGuard left) rfl rfl).trans (hCell.trans (if_congr (hGuard right).symm rfl rfl))

/-- Use the common packed original schedule for the two roster books. -/
theorem originalCanonicalGraphCoefficient_agrees_onSchedule {S : QFHEScheme} {κ L bits N m r : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (left right : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (hLen : left.length = right.length)
    (hTail : left.drop m = right.drop m) (pick : ℕ → Bool) (schedule : ℕ)
    (hPick : rspIndexedChoice calibration left.length defect coins = pick) (hSchedule : left.length = schedule) :
    OriginalCanonicalGraphCoefficientAgreement (N := N) (m := m) (r := r) P calibration defect left right coins pick schedule := by
  subst pick schedule
  exact originalCanonicalGraphCoefficient_agrees (N := N) (m := m) (r := r) P calibration defect left right coins hLen hTail

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphSourceSpectator


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12700
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private def cvqcPrivate15_originalModeRequestPath {P : Prover} {S : QFHEScheme} {κ depth : ℕ} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ depth windows family) (request : ℕ → RSPAttemptRequest) :
    NativeSourceLowFixedPath P S κ depth windows family :=
  {p with request := request}

private def cvqcPrivate15_completedSpectator {P : Prover} {S : QFHEScheme} {κ depth r m : ℕ} [NeZero r] {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ depth windows family) (hFull : windows.before.length = r*r)
    (fit : m ≤ r*r) (hKeep : r*r ≤ (p.log (r*r)).retained.length)
    (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (copied : Fin (r*r) → Bool) (s : RSPTagVertex r → Bool) (word : Qubits (r*r-m)) (ψ₀ : QState P.n) :=
  let X := {p.orientationHistory hFull hKeep input hInput false with copied := copied}
  nativeSourceGraphSpectatorKet fit marks s (nativeSourceGraphSpectatorLabelCompletion fit (X.graphLabels marks tags) word) ψ₀

/-- The exact source spectator comparison on a shared original raw schedule. -/
def OriginalRankedModeRequestSpectator {S : QFHEScheme} {κ L bits N r m : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (left right : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits)
    (pick : ℕ → Bool) : Prop :=
    let windows := rspSourceKeepWindows pick (r*r) N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (p : NativeSourceLowFixedPath P S κ L windows family) (hFull : windows.before.length = r*r)
      (_hRequest : p.request = rspIndexedRequest calibration defect left coins)
      (fit : m ≤ r*r),
    let q := cvqcPrivate15_originalModeRequestPath p (rspIndexedRequest calibration defect right coins)
    ∀ (hKeepP : r*r ≤ (p.log (r*r)).retained.length) (hKeepQ : r*r ≤ (q.log (r*r)).retained.length)
      (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
      (copied : Fin (r*r) → Bool) (s : RSPTagVertex r → Bool) (word : Qubits (r*r-m)) (ψ₀ : QState P.n),
    cvqcPrivate15_completedSpectator p hFull fit hKeepP marks tags input hInput copied s word ψ₀ =
    cvqcPrivate15_completedSpectator q hFull fit hKeepQ marks tags input hInput copied s word ψ₀

/-- The two canonical rosters carry exactly the same original unused
source and tag spectator when the mode books agree beyond the graph
prefix. The first replies of the unused sites keep their original
common completion. -/
theorem originalRankedModeRequest_spectator {S : QFHEScheme} {κ L bits N r m : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (left right : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (hLen : left.length = right.length)
    (hTail : left.drop m = right.drop m) (hSquare : left.length = r*r) :
    OriginalRankedModeRequestSpectator (N := N) (r := r) (m := m) P calibration defect left right coins
      (rspIndexedChoice calibration left.length defect coins) := by
  unfold OriginalRankedModeRequestSpectator
  intro windows family p hFull hRequest fit q hKeepP hKeepQ marks tags input hInput copied s word ψ₀
  let pick := rspIndexedChoice calibration left.length defect coins
  let L := {p.orientationHistory hFull hKeepP input hInput false with copied := copied}
  let R := {q.orientationHistory hFull hKeepQ input hInput false with copied := copied}
  have hPick (table : List RSPComputationMode) (hb : table.length = left.length) :
      sourceRequestPrepares (rspIndexedRequest calibration defect table coins) = pick :=
    (nativeSourceIndexedRequest_prepares calibration defect table coins).trans
      (congrArg (fun k => rspIndexedChoice calibration k defect coins) hb)
  have hSch := rspSourceKeepWindows_spec pick (r*r) N
  have hP : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N := by
    rw [hRequest,hPick left rfl]
    exact hSch.1
  have hQ : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares q.request) (r*r) N := by
    change windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares (rspIndexedRequest calibration defect right coins)) (r*r) N
    rw [hPick right hLen.symm]
    exact hSch.1
  have hBell := originalRankedModeRequest_checkedBell (N := N) P calibration defect left right coins hLen p hFull hRequest marks tags
  change nativeSourceGraphSpectatorKet fit marks s (nativeSourceGraphSpectatorLabelCompletion fit (L.graphLabels marks tags) word) ψ₀ =
    nativeSourceGraphSpectatorKet fit marks s (nativeSourceGraphSpectatorLabelCompletion fit (R.graphLabels marks tags) word) ψ₀
  apply nativeSourceGraphSpectatorKet_congr
  · intro j
    let z := nativeSourceGraphPrefixAddresses fit (.inr j)
    let i := Fin.cast hFull.symm (rspTagVertexOrder r z)
    have hUnused : m ≤ i.val := by
      change m ≤ (rspTagVertexOrder r ((rspTagVertexOrder r).symm
        (finCongr (Nat.add_sub_of_le fit) (finSumFinEquiv (.inr j))))).val
      rw [Equiv.apply_symm_apply,finSumFinEquiv_apply_right]
      change m ≤ m+j.val
      omega
    let clk := (windows.before.get i).2
    have hCount : (rspKeptIndices pick (r*r) clk).length = i.val := by
      have hLength := (congrArg List.length hSch.1).symm.trans (List.length_map Prod.snd)
      let a := Fin.cast hLength.symm i
      have hAt : (rspKeptIndices pick (r*r) N).get a = clk := by
        have hMap : i.val < (windows.before.map Prod.snd).length := by simpa only [List.length_map] using i.isLt
        have h := congrArg (fun xs : List ℕ => xs[i.val]?) hSch.1
        change (windows.before.map Prod.snd)[i.val]? = (rspKeptIndices pick (r*r) N)[a.val]? at h
        rw [List.getElem?_eq_getElem hMap,List.getElem?_eq_getElem a.isLt] at h
        have he := Option.some.inj h
        rw [List.getElem_map] at he
        exact he.symm
      have h := (rspKeptIndices_rank pick (r*r) N a.val a.isLt).2.2
      change (rspKeptIndices pick (r*r) ((rspKeptIndices pick (r*r) N).get a)).length = i.val at h
      rwa [hAt] at h
    have hSameReq : p.request clk = q.request clk := by
      rw [hRequest]
      change rspIndexedRequest calibration defect left coins clk = rspIndexedRequest calibration defect right coins clk
      apply rspIndexedRequest_eq_of_clockAxis calibration defect left right coins coins clk hLen (fun _ => rfl) rfl rfl
      intro _
      let slot := (rspKeptIndices pick left.length clk).length
      change (left.getD slot .computational).axis _ = (right.getD slot .computational).axis _
      have hSlot : slot = i.val := (congrArg (fun k => (rspKeptIndices pick k clk).length) hSquare).trans hCount
      rw [hSlot]
      have hMode := congrArg (fun table : List RSPComputationMode => table.getD (i.val-m) .computational) hTail
      rw [show left.getD i.val .computational = right.getD i.val .computational by
        simpa only [List.getD_eq_getElem?_getD,List.getElem?_drop,Nat.add_sub_of_le hUnused] using hMode]
    change nativeSourceGraphSpectatorLabelCompletion fit (L.graphLabels marks tags) word z 0 =
      nativeSourceGraphSpectatorLabelCompletion fit (R.graphLabels marks tags) word z 0
    rw [nativeSourceGraphSpectatorLabelCompletion_unused,nativeSourceGraphSpectatorLabelCompletion_unused]
    have hFirstP := p.graphLabels_first hFull hSch.2 hP hKeepP input hInput false copied marks tags z
    have hFirstQ := q.graphLabels_first hFull hSch.2 hQ hKeepQ input hInput false copied marks tags z
    change ((L.graphLabels marks tags z 0).1,word j) = ((R.graphLabels marks tags z 0).1,word j)
    rw [hFirstP,hFirstQ,hSameReq]
  · intro z j
    by_cases h : z ∈ marks
    · simp only [nativeSourceGraphSpectatorLabelCompletion,Fin.cons_succ,NativeSourceOrientationHistory.graphLabels,
        NativeSourceOrientationHistory.labels,if_pos h]
    · simp only [nativeSourceGraphSpectatorLabelCompletion,Fin.cons_succ,NativeSourceOrientationHistory.graphLabels,
        NativeSourceOrientationHistory.labels,if_neg h]
      exact congrFun hBell.2.2.1 (z,j) |>.symm

/-- Use the actual shared original source schedule for the spectator. -/
theorem originalRankedModeRequest_spectator_onSchedule {S : QFHEScheme} {κ L bits N r m : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (left right : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (hLen : left.length = right.length)
    (hTail : left.drop m = right.drop m) (hSquare : left.length = r*r) (pick : ℕ → Bool)
    (hPick : rspIndexedChoice calibration left.length defect coins = pick) :
    OriginalRankedModeRequestSpectator (N := N) (r := r) (m := m) P calibration defect left right coins pick := by
  subst pick
  exact originalRankedModeRequest_spectator (N := N) (r := r) (m := m) P calibration defect left right coins hLen hTail hSquare

end

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphSourceCell


set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 12700
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel RSPMBQCSharedReplay
open Distillation CCZInjection MBQCPadWord
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate16_Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev cvqcPrivate16_Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ
private abbrev cvqcPrivate16_Ref (r m : ℕ) (S : Type*) := Qubits (r*r-m) × S
private abbrev cvqcPrivate16_Seed (p : List MBQCCopyPlan) := (Fin (mbqcPlanVertices p) → Key) × Qubits (mbqcPlanVertices p)
private abbrev cvqcPrivate16_Source (P : Prover) (r : ℕ) [NeZero r] (S : Type*) := Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × S) ℂ

/-- A shared source Fourier letter supplies the physical diagonal on
an admitted private roster, with the exact supported graph reader at
its transported Bell, edge and terminal paths. -/
theorem originalRankedGraphSourceCell_valid {A O S : Type*} [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S]
    {P : Prover} {front prior Vfy : ClassicalVerifier} {lam : ℕ} {C : TargetCircuit} {decode : Str → Option O}
    {r m stop cap : ℕ} [NeZero r] {p q : List MBQCCopyPlan}
    (master : MBQCOriginalRankedGraphRecord P p (cvqcPrivate16_Ref r m S) cap (stop+1))
    (geom : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : m = mbqcPlanVertices p) (hq : m = mbqcPlanVertices q) (fit : m ≤ r*r)
    (marks : Finset (Fin (r*r))) (equatorial : Fin (r*r) → Prop)
    (H : cvqcPrivate16_Den P) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4) (count bound : ℕ) (η : cvqcPrivate16_Ref r m S → ℂ)
    (K : OriginalGraphSourceLabels p (hp ▸ fit) marks equatorial → cvqcPrivate16_Source P r S)
    (L : OriginalGraphSourceLabels q (hq ▸ fit) marks equatorial → cvqcPrivate16_Source P r S)
    (ν : OriginalGraphSourceLabels p (hp ▸ fit) marks equatorial)
    (columns : ∀ i : Fin q.length, 0 < q[i].shape.columns) (selected : A ↪ cvqcPrivate16_Rows q)
    (active : Bool) (log : RSPAttemptLog) (witness : cvqcPrivate16_Seed q → Str × Transcript)
    (a : Outcome P.steps[stop]?)
    (read : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds q) →
      Path P (stop+1+mbqcPlanEdgeRounds q) (mbqcOriginalTerminalSizes q).sum →
      (A → ZMod 2 × ZMod 2) → cvqcPrivate16_Den P →ₗ[ℂ] (O → ℂ))
    (hObserve : active = true → protocolNativeGraphOriginalRecordedObserverSupported (Ref := cvqcPrivate16_Ref r m S)
      front prior Vfy P lam C stop r decode q columns witness log selected read)
    (hCoeff : active = true → ∀ key : Fin (mbqcPlanVertices p) → Key,
      K (originalGraphSourceWord p (hp ▸ fit) marks equatorial key) =
        L (originalGraphSourceWord q (hq ▸ fit) marks equatorial (key ∘ (finCongr (congrArg mbqcVertexCount geom)).symm))) :
    ∃ letter : OriginalGraphSourceLabels p (hp ▸ fit) marks equatorial ≃ OriginalGraphSourceLabels q (hq ▸ fit) marks equatorial,
      (∀ key : Fin (mbqcPlanVertices p) → Key,
        originalGraphSourceWord q (hq ▸ fit) marks equatorial (key ∘ (finCongr (congrArg mbqcVertexCount geom)).symm) =
          letter (originalGraphSourceWord p (hp ▸ fit) marks equatorial key)) ∧
      let u := originalGraphSourceCommonSide p hp fit marks equatorial H conjugate pauli count bound η K ν
      let v := originalGraphSourceCommonSide q hq fit marks equatorial H conjugate pauli count bound η L (letter ν)
      let observe (f : master.LiteralPhysicalPath) := let t := master.literalPhysicalPathEquiv geom f; read a t.1 t.2.2
      let cell : OriginalRankedGraphPositiveCell master A O q := ⟨geom,v,selected,columns,active,observe⟩
      cell.Valid front prior Vfy lam C decode marks η u := by
  obtain ⟨letter,hLetter,hGeometry⟩ := originalGraphSourceCommonSide_geometry geom hp hq fit marks equatorial
    H conjugate pauli count bound η K L
  refine ⟨letter,hLetter,⟨?_,?_,?_,rfl,?_⟩⟩
  · intro f h
    let t := master.literalPhysicalPathEquiv geom f
    exact (hObserve h).toSelectedGraphObserver a t.1 t.2.2
  · intro h
    exact (hGeometry (hCoeff h) ν).1
  · intro h
    exact (hGeometry (hCoeff h) ν).2
  · intro i hi
    exact originalGraphSourceCommonSide_charge_zero q hq fit marks equatorial H conjugate pauli count bound η L (letter ν) i hi

end

end QSampVerif.HNTest.NativeMeasurement

end


