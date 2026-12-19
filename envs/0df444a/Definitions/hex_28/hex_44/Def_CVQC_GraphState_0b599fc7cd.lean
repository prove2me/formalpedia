-- Prove2me | Definitions.hex_28.hex_44.Def_CVQC_GraphState_0b599fc7cd
-- name    : CVQC_GraphState_0b599fc7cd
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T09:35:27.765399+00:00
-- url     : https://prove2.me/theorems/2844bcdb-2809-5102-ac1f-00b04e3f203f
-- title:
--   Pristine Reference Partition
-- statement:
--   - **Pristine Reference Partition.** The same real reference can be accumulated monotonically on every genuinely admitted original raw source cell.
--   - **Pristine Literal Ranked Raw Fold.** At a fixed original roster the ranked marked sector reads the shared physical source chart with that roster's actual mode book.
--   - **Pristine Raw Cauchy.** Cauchy–Schwarz on the original common raw source chart combines the two reference masses after summing physical source records with their exact weights. It needs a cross bound only on admitted cells.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolNativePristineReferencePartition](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineReferencePartition.lean), [Lem_QSampVerif_ProtocolNativePristineLiteralRankedRawFold](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineLiteralRankedRawFold.lean), [Lem_QSampVerif_ProtocolNativePristineRawCauchy](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineRawCauchy.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineReferencePartition.lean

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

import Definitions.hex_b9.hex_02.Def_CVQC_GraphState_210b05c854
import Definitions.hex_c8.hex_15.Def_CVQC_GraphState_be85d556ba


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineReferencePartition


set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 15200

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeLabel NativeLabel.MarkedSourcePrepass
open scoped Classical

/-- The same real reference can be accumulated monotonically on
every genuinely admitted original raw source cell. -/
theorem nativeSourcePristineGraphRawFold_referenceMono {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (left right : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f)
    (hLe : ∀ bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      left bg full outside raw outTags unchecked tail s tags ≤ right bg full outside raw outTags unchecked tail s tags) :
    let fold (read : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f) :=
      (nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f
        (fun bg full outside raw outTags unchecked tail s tags =>
          (read bg full outside raw outTags unchecked tail s tags : ℂ))).re
    fold left ≤ fold right := by
  intro fold
  unfold fold nativeSourcePristineGraphRawFold nativeSourcePristineGraphOuterFold
  have hComplexRe (c : ℝ) (z : ℂ) : (((c : ℂ) • z).re) = c*z.re := by simp [smul_eq_mul,Complex.mul_re]
  simp only [← Complex.ofReal_natCast,← Complex.ofReal_inv,hComplexRe,Complex.re_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun bg _ => ?_
  by_cases hFull :
      (rspSourceKeepWindows (nativeSourcePristineGraphPick p N K cipher bg) (p.side*p.side) N).before.length = p.side*p.side
  · simp only [dif_pos hFull,Complex.smul_re,Complex.re_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun outside _ => ?_
    unfold nativeSourcePristineRawCellFold
    simp only [Complex.smul_re,Complex.re_sum,Complex.ofReal_re]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun raw _ => Finset.sum_le_sum fun outTags _ =>
      Finset.sum_le_sum fun unchecked _ => Finset.sum_le_sum fun tail _ => Finset.sum_le_sum fun s hs => ?_
    have hW : 0 ≤ nativeSourceFixedOrientationWeight
        ((T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding).map
          (rspTagVertexOrder p.side).toEmbedding) := by
      unfold nativeSourceFixedOrientationWeight
      positivity
    apply mul_le_mul_of_nonneg_left _ hW
    exact Finset.sum_le_sum fun tags _ => hLe bg hFull outside raw outTags unchecked tail s tags (Finset.mem_filter.mp hs).2
  · simp only [dif_neg hFull,Complex.zero_re,le_refl]

/-- Split one original source reference by any recorded sector. Each
raw cell contributes exactly once if its record is admitted. -/
theorem nativeSourcePristineGraphRawFold_referencePartition {S : QFHEScheme} {A : Type*} [Fintype A] [DecidableEq A]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (sector : NativeSourcePristineGraphRawReader (S := S) (Y := Option A) P p N K m hK hSize cipher reference T f)
    (ref : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f) :
    let fold (read : NativeSourcePristineGraphRawReader (S := S) (Y := ℂ) P p N K m hK hSize cipher reference T f) :=
      nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f read
    let w (a : A) : NativeSourcePristineGraphRawReader (S := S) (Y := ℂ) P p N K m hK hSize cipher reference T f :=
      fun bg full outside raw outTags unchecked tail s tags =>
        if sector bg full outside raw outTags unchecked tail s tags = some a then
          (ref bg full outside raw outTags unchecked tail s tags : ℂ) else 0
    (∑ a : A, (fold (w a)).re) =
      (fold (fun bg full outside raw outTags unchecked tail s tags =>
        if (sector bg full outside raw outTags unchecked tail s tags).isSome then
          (ref bg full outside raw outTags unchecked tail s tags : ℂ) else 0)).re := by
  intro fold w
  let packed : NativeSourcePristineGraphRawReader (S := S) (Y := A → ℂ) P p N K m hK hSize cipher reference T f :=
    fun bg full outside raw outTags unchecked tail s tags a => w a bg full outside raw outTags unchecked tail s tags
  let data := nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f packed
  let proj (a : A) : (A → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj a
  let total : (A → ℂ) →ₗ[ℂ] ℂ := ∑ a : A, proj a
  have hProj (a : A) : data a = fold (w a) :=
    nativeSourcePristineGraphRawFold_map P p N K m hK hSize cipher reference t T f packed (proj a)
  rw [← Complex.re_sum]
  simp only [← hProj]
  have hTotal : total data = ∑ a : A, data a := by
    simp only [total,proj,LinearMap.sum_apply,LinearMap.proj_apply]
  rw [← hTotal]
  rw [show total data = _ from nativeSourcePristineGraphRawFold_map P p N K m hK hSize cipher reference t T f packed total]
  apply congrArg Complex.re
  apply nativeSourcePristineGraphRawFold_congr P p N K m hK hSize cipher reference t T f
  intro bg full outside raw outTags unchecked tail s tags marks hSmall
  simp only [total,LinearMap.sum_apply,proj,LinearMap.proj_apply,packed,w]
  cases h : sector bg full outside raw outTags unchecked tail s tags
  · simp only [Option.isSome_none,Bool.false_eq_true,if_false,reduceCtorEq,Finset.sum_const_zero]
  · rename_i a
    simp only [Option.isSome_some,if_true,Option.some.injEq]
    rw [Finset.sum_eq_single a]
    · rw [if_pos rfl]
    · intro j _ hne
      exact if_neg (Ne.symm hne)
    · exact fun hNot => (hNot (Finset.mem_univ a)).elim

/-- The source reference is positive at each genuine raw cell before
recording any of its disjoint marked-sector classifications. -/
theorem nativeSourcePristineGraphReferenceReader_nonneg {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (hModes : p.modes.length = K)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (right : Bool) :
    let ref := nativeSourcePristineGraphReferenceReader (S := S) P p N K m hK hSize hModes cipher reference anchor T f right
    ∀ bg full outside raw outTags unchecked tail s tags, 0 ≤ ref bg full outside raw outTags unchecked tail s tags := by
  intro ref bg full outside raw outTags unchecked tail s tags
  unfold ref nativeSourcePristineGraphReferenceReader nativeSourcePristineRawReferenceCell
  dsimp only
  apply mul_nonneg (Nat.cast_nonneg _)
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun a _ => nativeSourceOriginalGraphAxisReference_nonneg _ _ _ _ _ _ _ _ _

/-- The actual marked-sector guards share the original unit reference
budget. A cell that fails a fixed majority or marked reply condition can
return no sector, and the two sign branches never duplicate its mass. -/
theorem nativeSourcePristineGraphReferenceFold_partition_le_one {S : QFHEScheme} {A : Type*} [Fintype A] [DecidableEq A]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (hModes : p.modes.length = K)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (right : Bool)
    (hNormalized : ∀ setup,
      let marked := nativeSourceCastFamily hModes.symm T f
      nativeSourceCanonicalPristineMixedReferenceMass P p N (hModes.trans hK) setup cipher reference anchor marked.1 marked.2 right ≤ 1)
    (sector : NativeSourcePristineGraphRawReader (S := S) (Y := Option A) P p N K m hK hSize cipher reference T f) :
    let ref := nativeSourcePristineGraphReferenceReader P p N K m hK hSize hModes cipher reference anchor T f right
    let out (a : A) :=
      nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f
        (fun bg full outside raw outTags unchecked tail s tags =>
          if sector bg full outside raw outTags unchecked tail s tags = some a then
            (ref bg full outside raw outTags unchecked tail s tags : ℂ) else 0)
    (∑ a : A, (out a).re) ≤ 1 := by
  intro ref out
  have hPartition := nativeSourcePristineGraphRawFold_referencePartition P p N K m hK hSize cipher reference t T f sector ref
  refine hPartition.le.trans ?_
  let kept : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f :=
    fun bg full outside raw outTags unchecked tail s tags =>
      if (sector bg full outside raw outTags unchecked tail s tags).isSome then
        ref bg full outside raw outTags unchecked tail s tags else 0
  have hCompare (bg) (full) (outside) (raw) (outTags) (unchecked) (tail) (s) (tags) :
      kept bg full outside raw outTags unchecked tail s tags ≤ ref bg full outside raw outTags unchecked tail s tags := by
    unfold kept
    split
    · exact le_rfl
    · exact nativeSourcePristineGraphReferenceReader_nonneg P p N K m hK hSize hModes cipher reference anchor T f right
        bg full outside raw outTags unchecked tail s tags
  have hControl := nativeSourcePristineGraphRawFold_referenceMono P p N K m hK hSize cipher reference t T f kept ref
    (fun bg full outside raw outTags unchecked tail s tags _ => hCompare bg full outside raw outTags unchecked tail s tags)
  have hTaken := hControl.trans (nativeSourcePristineGraphReferenceFold_le_one P p N K m hK hSize hModes cipher
    reference anchor t T f right hNormalized)
  simpa only [kept,apply_ite Complex.ofReal,Complex.ofReal_zero] using hTaken

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineLiteralRankedRawFold


set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 17000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolNativePristineRankedMarkedSector
  protocolPreparationPublicSetup protocolPreparationGeometry protocolCoinPrecision protocolScale
  protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput TargetCircuit.encode

noncomputable def protocolNativePristineRankedPhysicalRawReader {S : QFHEScheme}
    (front prior V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (P : Prover)
    (p : RSPPublicSetup) [NeZero p.side] (N m K : ℕ) (hModes : K = p.modes.length)
    (hGrid : p.modes.length = p.side*p.side) (plans : List MBQCCopyPlan)
    (hSize : mbqcPlanVertices plans ≤ p.side*p.side) (after : Str) (width : ℕ)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (majority : Bool) {t : ℕ} (q : Fin t → Fin 4)
    (word : ↥T → Qubits 9) (neg : Bool) (o : Qubits width) :
    (Fin m → Qubits 4) → Qubits m → NativeSourceCanonicalBranchReader (S := S) P p N ℂ :=
  let marks := nativeSourceCastFamily hModes T f
  fun pad mask =>
    let later := List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after
    let physical := protocolNativePristinePhysicalSourceBranch (S := S) front prior V P lam C p N plans hSize later
      (fun s => nativeOutputWord width (some s)) (fun i => if i = o then 1 else 0) t q
    nativeSourcePristineMarkedSectorBranch P p N hGrid marks.1 q physical majority
      (nativeSourceCastFamilyReply hModes T f word) neg

/-- At a fixed original roster the ranked marked sector reads the
shared physical source chart with that roster's actual mode book. -/
theorem protocolNativePristineRankedMarkedSector_onSharedRaw
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (referenceTape : Str)
    (roster : PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C))
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (f : ↥T → SourceDefectFamily) (majority : Bool) (q : Fin (256*(8*protocolScale lam C.encode.length)) → Fin 4)
    (word : ↥T → Qubits 9) (neg : Bool) (o : Qubits width) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let μ := protocolScale lam C.encode.length
    let slots := protocolPreparationCoinSlots lam C
    let after := List.ofFn (encodePreparationCoins slots (protocolCoinPrecision μ) roster.1 roster.2)
    let tape := List.replicate boundary false++after
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let baseline := protocolRosterPlansFromTape lam C boundary referenceTape
    let baseSetup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length baseline
    ∀ (p : RSPPublicSetup) (hp : p = baseSetup),
    let actual : RSPPublicSetup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let modes := actual.modes
    let qSetup : RSPPublicSetup := {p with modes := modes}
    let K := (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
    let m := mbqcVertexCount (protocolPreparationGeometry lam C)
    let hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
    let hBaseGeo := protocolRosterPlansFromTape_geometry lam C boundary referenceTape
    let hS := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length baseline hBaseGeo).1.trans
      (congrArg RSPPublicSetup.side hp.symm)
    let hK : K = p.side*p.side := congrArg (fun n : ℕ => n*n) hS
    let hs' := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).1
    let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
    let hMode : modes.length = K := h.2.2.2.2.trans (congrArg (fun n : ℕ => n*n) hs').symm
    let hBase : p.Valid := hp.symm ▸ protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length baseline
    let _ : NeZero p.side := ⟨hBase.2.2.2.1.ne'⟩
    let hSize : m ≤ p.side*p.side := hK ▸ protocolPreparationPublic_fits lam C
    let hPlaced : mbqcPlanVertices plans ≤ qSetup.side*qSetup.side :=
      (congrArg mbqcVertexCount hGeo).le.trans hSize
    let N := rspAttemptCount p.calibration K p.defect
    let read := protocolNativePristineRankedPhysicalRawReader (S := S) front prior V lam C P qSetup N m K hMode.symm
      (hMode.trans hK) plans hPlaced after width T f majority q word neg o
    protocolNativePristineRankedMarkedSector S b front prior V suffix offset family lam C P reference width
      roster T f majority q word neg o =
    nativeSourcePristineGraphRawFold (S := S) P p N K m hK hSize (fun _ => default) reference (256*(8*μ) : ℕ) T f
      (nativeSourcePristineGraphModeCellReader P p N K m hK hSize modes hMode (fun _ => default) reference (fun _ => 0) T f read) := by
  intro x boundary μ slots after tape plans baseline baseSetup p hp actual modes qSetup K m hGeo hBaseGeo hS hK hs' h hMode hBase inst
    hSize hPlaced N read
  let _ : NeZero p.side := inst
  let originalCount := rspAttemptCount actual.calibration actual.modes.length actual.defect
  have hCommon : qSetup = actual :=
    (congrArg (fun r : RSPPublicSetup => {r with modes := modes}) hp).trans
      (protocolNativePristineGraphSetup_modes b lam C (family lam C) (suffix x).length boundary referenceTape tape).1
  have hCount : originalCount = N :=
    (congrArg (fun p => rspAttemptCount p.calibration p.modes.length p.defect) hCommon.symm).trans
      (congrArg (fun K => rspAttemptCount p.calibration K p.defect) hMode)
  let graph (p' : RSPPublicSetup) [NeZero p'.side] (n : ℕ) (hIndex : K = p'.modes.length)
      (hGrid : p'.modes.length = p'.side*p'.side) (hPhysical : mbqcPlanVertices plans ≤ p'.side*p'.side) :=
    let marked := nativeSourceCastFamily hIndex T f
    nativeSourceCanonicalPristineGraphRawMean P p' n m hGrid ((congrArg mbqcVertexCount hGeo).symm.le.trans hPhysical)
      (fun _ => default) reference (fun _ => 0) (256*(8*μ) : ℕ) marked.1 marked.2
      (protocolNativePristineRankedPhysicalRawReader (S := S) front prior V lam C P p' n m K hIndex hGrid plans hPhysical after width
        T f majority q word neg o)
  have hGraph (p₁ p₂ : RSPPublicSetup) [NeZero p₁.side] [NeZero p₂.side]
      (n₁ n₂ : ℕ) (h₁ : K = p₁.modes.length) (h₂ : K = p₂.modes.length)
      (hg₁ : p₁.modes.length = p₁.side*p₁.side) (hg₂ : p₂.modes.length = p₂.side*p₂.side)
      (hf₁ : mbqcPlanVertices plans ≤ p₁.side*p₁.side) (hf₂ : mbqcPlanVertices plans ≤ p₂.side*p₂.side)
      (he : p₁ = p₂) (hn : n₁ = n₂) :
      graph p₁ n₁ h₁ hg₁ hf₁ = graph p₂ n₂ h₂ hg₂ hf₂ := by subst p₂; subst n₂; rfl
  let _ : NeZero actual.side := ⟨h.2.2.2.1.ne'⟩
  have hActualFit : mbqcPlanVertices plans ≤ actual.side*actual.side :=
    (congrArg (fun rp => mbqcPlanVertices plans ≤ rp.side*rp.side) hCommon).mp hPlaced
  have hOriginal : protocolNativePristineRankedMarkedSector S b front prior V suffix offset family lam C P reference width
      roster T f majority q word neg o =
      graph actual originalCount hMode.symm h.2.2.2.2 hActualFit :=
    protocolNativePristineRankedMarkedSector_rawCells hFront lam C P reference width roster T f majority q word neg o
  have hMoved := hGraph actual qSetup originalCount N hMode.symm hMode.symm h.2.2.2.2
    (hMode.trans hK) hActualFit hPlaced hCommon.symm hCount
  have hShared := nativeSourceCanonicalPristineGraphRawMean_commonModeChart P p N K m hK hSize modes hMode
    (fun _ => default) reference (fun _ => 0) (256*(8*μ) : ℕ) T f read
  exact hOriginal.trans (hMoved.trans hShared)

/-- For the literal decoded original rosters, average the full
guarded rank fiber inside each common raw source cell. The supplied
profile contributes its exact indicator in that original average. -/
theorem protocolNativePristineRankedMarkedSector_rosterOnSharedRaw
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (referenceTape : Str)
    (profile : PreparationExactCoins (protocolPreparationCoinSlots lam C) ×
      PreparationPermutations (protocolPreparationCoinSlots lam C) → Bool)
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (f : ↥T → SourceDefectFamily) (majority : Bool) (q : Fin (256*(8*protocolScale lam C.encode.length)) → Fin 4)
    (word : ↥T → Qubits 9) (neg : Bool) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let μ := protocolScale lam C.encode.length
    let slots := protocolPreparationCoinSlots lam C
    let Roster := PreparationExactCoins slots × PreparationPermutations slots
    let baseline := protocolRosterPlansFromTape lam C boundary referenceTape
    let baseSetup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length baseline
    ∀ (p : RSPPublicSetup) (hp : p = baseSetup),
    let K := (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
    let m := mbqcVertexCount (protocolPreparationGeometry lam C)
    let hBaseGeo := protocolRosterPlansFromTape_geometry lam C boundary referenceTape
    let hS := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length baseline hBaseGeo).1.trans
      (congrArg RSPPublicSetup.side hp.symm)
    let hK : K = p.side*p.side := congrArg (fun n : ℕ => n*n) hS
    let hBase : p.Valid := hp.symm ▸ protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length baseline
    let _ : NeZero p.side := ⟨hBase.2.2.2.1.ne'⟩
    let hSize : m ≤ p.side*p.side := hK ▸ protocolPreparationPublic_fits lam C
    let N := rspAttemptCount p.calibration K p.defect
    let rosterRead (roster : Roster) :
        NativeSourcePristineGraphRawReader (S := S) (Y := Qubits width → ℂ)
          P p N K m hK hSize (fun _ => default) reference T f :=
      let after := List.ofFn (encodePreparationCoins slots (protocolCoinPrecision μ) roster.1 roster.2)
      let tape := List.replicate boundary false++after
      let plans := protocolRosterPlansFromTape lam C boundary tape
      let actual : RSPPublicSetup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
      let modes := actual.modes
      let qSetup : RSPPublicSetup := {p with modes := modes}
      let hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
      let hs' := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).1
      let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
      let hMode : modes.length = K := h.2.2.2.2.trans (congrArg (fun n : ℕ => n*n) hs').symm
      let hPlaced : mbqcPlanVertices plans ≤ qSetup.side*qSetup.side :=
        (congrArg mbqcVertexCount hGeo).le.trans hSize
      fun bg full outside raw outTags unchecked tail s tags o =>
        let physical := protocolNativePristineRankedPhysicalRawReader (S := S) front prior V lam C P qSetup N m K hMode.symm
          (hMode.trans hK) plans hPlaced after width T f majority q word neg o
        let read := nativeSourcePristineGraphModeCellReader P p N K m hK hSize modes hMode
          (fun _ => default) reference (fun _ => 0) T f physical
        read bg full outside raw outTags unchecked tail s tags
    (Fintype.card Roster : ℂ)⁻¹ • (∑ roster : Roster,
      if profile roster then protocolNativePristineRankedMarkedSector S b front prior V suffix offset family lam C P reference width
        roster T f majority q word neg else 0) =
    nativeSourcePristineGraphRawFold (S := S) P p N K m hK hSize (fun _ => default) reference (256*(8*μ) : ℕ) T f
      (fun bg full outside raw outTags unchecked tail s tags =>
        (Fintype.card Roster : ℂ)⁻¹ • ∑ u : Roster,
          if profile u then rosterRead u bg full outside raw outTags unchecked tail s tags else 0) := by
  intro x boundary μ slots Roster baseline baseSetup p hp K m hBaseGeo hS hK hBase inst hSize N rosterRead
  let _ : NeZero p.side := inst
  let sourceFold (r : Roster) := nativeSourcePristineGraphRawFold P p N K m hK hSize (fun _ => default) reference
    (256*(8*μ) : ℕ) T f (rosterRead r)
  have hReplay (r : Roster) : protocolNativePristineRankedMarkedSector S b front prior V suffix offset family lam C P reference width
      r T f majority q word neg = sourceFold r := by
    funext o
    have hPart := protocolNativePristineRankedMarkedSector_onSharedRaw (prior := prior) (V := V) hFront lam C P reference width referenceTape r
      T f majority q word neg o p hp
    have hProjection := nativeSourcePristineGraphRawFold_map P p N K m hK hSize (fun _ => default) reference
      (256*(8*μ) : ℕ) T f (rosterRead r) (LinearMap.proj o : (Qubits width → ℂ) →ₗ[ℂ] ℂ)
    exact hPart.trans hProjection.symm
  rw [show ((Fintype.card Roster : ℂ)⁻¹ • (∑ r : Roster,
      if profile r then protocolNativePristineRankedMarkedSector S b front prior V suffix offset family lam C P reference width
        r T f majority q word neg else 0)) =
      (Fintype.card Roster : ℂ)⁻¹ • (∑ r : Roster, if profile r then sourceFold r else 0) by
    simp only [hReplay]]
  exact nativeSourcePristineGraphRawFold_uniformRoster P p N K m hK hSize (fun _ => default) reference
    (256*(8*μ) : ℕ) T f profile rosterRead

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineRawCauchy


set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 14000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeLabel NativeLabel.MarkedSourcePrepass
open scoped Classical

private def cvqcPrivate3_rawCellCauchy (a : Fin 3 → ℂ) : Prop :=
  0 ≤ (a 0).re ∧ 0 ≤ (a 1).re ∧ (a 2).re ≤ Real.sqrt ((a 0).re*(a 1).re)

private theorem cvqcPrivate3_rawCellCauchy_zero : cvqcPrivate3_rawCellCauchy 0 := by
  simp only [cvqcPrivate3_rawCellCauchy,Pi.zero_apply,Complex.zero_re,mul_zero,Real.sqrt_zero,le_rfl,and_self]

private theorem cvqcPrivate3_rawCellCauchy_smul (c : ℝ) (hc : 0 ≤ c) (a : Fin 3 → ℂ) (ha : cvqcPrivate3_rawCellCauchy a) :
    cvqcPrivate3_rawCellCauchy (c • a) := by
  rcases ha with ⟨hl,hr,ht⟩
  simp only [cvqcPrivate3_rawCellCauchy,Pi.smul_apply,Complex.smul_re]
  refine ⟨mul_nonneg hc hl,mul_nonneg hc hr,?_⟩
  calc
    _ ≤ c*Real.sqrt ((a 0).re*(a 1).re) := mul_le_mul_of_nonneg_left ht hc
    _ = Real.sqrt ((c*(a 0).re)*(c*(a 1).re)) := by
      rw [show (c*(a 0).re)*(c*(a 1).re) = c^2*((a 0).re*(a 1).re) by ring]
      rw [Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]

private theorem cvqcPrivate3_rawCellCauchy_sum {I : Type*} (s : Finset I) (a : I → Fin 3 → ℂ)
    (h : ∀ i ∈ s, cvqcPrivate3_rawCellCauchy (a i)) : cvqcPrivate3_rawCellCauchy (∑ i ∈ s, a i) := by
  have hL (i : I) (hi : i ∈ s) : 0 ≤ (a i 0).re := (h i hi).1
  have hR (i : I) (hi : i ∈ s) : 0 ≤ (a i 1).re := (h i hi).2.1
  have hL' := Finset.sum_nonneg hL
  simp only [cvqcPrivate3_rawCellCauchy,Finset.sum_apply,Complex.re_sum]
  refine ⟨hL',Finset.sum_nonneg hR,?_⟩
  calc
    _ ≤ ∑ i ∈ s, Real.sqrt ((a i 0).re*(a i 1).re) := Finset.sum_le_sum (fun i hi => (h i hi).2.2)
    _ = ∑ i ∈ s, Real.sqrt (a i 0).re*Real.sqrt (a i 1).re :=
      Finset.sum_congr rfl (fun i hi => Real.sqrt_mul (hL i hi) _)
    _ ≤ Real.sqrt (∑ i ∈ s, (a i 0).re)*Real.sqrt (∑ i ∈ s, (a i 1).re) :=
      by
        have hSqL : (∑ i ∈ s, (Real.sqrt (a i 0).re)^2) = ∑ i ∈ s, (a i 0).re :=
          Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hL i hi)
        have hSqR : (∑ i ∈ s, (Real.sqrt (a i 1).re)^2) = ∑ i ∈ s, (a i 1).re :=
          Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hR i hi)
        simpa only [hSqL,hSqR] using Real.sum_mul_le_sqrt_mul_sqrt s
          (fun i => Real.sqrt (a i 0).re) (fun i => Real.sqrt (a i 1).re)
    _ = _ := (Real.sqrt_mul hL' _).symm

private theorem cvqcPrivate3_graphRawFold_rawCellCauchy {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (a : NativeSourcePristineGraphRawReader (S := S) (Y := Fin 3 → ℂ) P p N K m hK hSize cipher reference T f)
    (h : ∀ bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      cvqcPrivate3_rawCellCauchy (a bg full outside raw outTags unchecked tail s tags)) :
    cvqcPrivate3_rawCellCauchy (nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f a) := by
  unfold nativeSourcePristineGraphRawFold nativeSourcePristineGraphOuterFold
  have hAsReal (d : ℕ) (x : Fin 3 → ℂ) : ((d : ℂ)⁻¹) • x = ((d : ℝ)⁻¹) • x := by
    funext i
    simp only [Pi.smul_apply,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,smul_eq_mul]
  rw [hAsReal]
  apply cvqcPrivate3_rawCellCauchy_smul _ (by positivity)
  apply cvqcPrivate3_rawCellCauchy_sum
  intro bg _
  by_cases hFull :
      (rspSourceKeepWindows (nativeSourcePristineGraphPick p N K cipher bg) (p.side*p.side) N).before.length = p.side*p.side
  · simp only [dif_pos hFull]
    apply cvqcPrivate3_rawCellCauchy_smul _ (by positivity)
    apply cvqcPrivate3_rawCellCauchy_sum
    intro outside _
    unfold nativeSourcePristineRawCellFold
    apply cvqcPrivate3_rawCellCauchy_smul _ (by positivity)
    apply cvqcPrivate3_rawCellCauchy_sum
    intro raw _
    apply cvqcPrivate3_rawCellCauchy_sum
    intro outTags _
    apply cvqcPrivate3_rawCellCauchy_sum
    intro unchecked _
    apply cvqcPrivate3_rawCellCauchy_sum
    intro tail _
    apply cvqcPrivate3_rawCellCauchy_sum
    intro s hs
    apply cvqcPrivate3_rawCellCauchy_smul _ (by unfold nativeSourceFixedOrientationWeight; positivity)
    apply cvqcPrivate3_rawCellCauchy_sum
    intro tags _
    exact h bg hFull outside raw outTags unchecked tail s tags (Finset.mem_filter.mp hs).2
  · simp only [dif_neg hFull]
    exact cvqcPrivate3_rawCellCauchy_zero

/-- Cauchy–Schwarz on the original common raw source chart combines
the two reference masses after summing physical source records with
their exact weights. It needs a cross bound only on admitted cells. -/
theorem nativeSourcePristineGraphRawFold_cauchy {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (left right cross : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f)
    (h : ∀ bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      let l := left bg full outside raw outTags unchecked tail s tags
      let r := right bg full outside raw outTags unchecked tail s tags
      0 ≤ l ∧ 0 ≤ r ∧ cross bg full outside raw outTags unchecked tail s tags ≤ Real.sqrt (l*r)) :
    let fold (read : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f) :=
      (nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f
        (fun bg full outside raw outTags unchecked tail s tags =>
          (read bg full outside raw outTags unchecked tail s tags : ℂ))).re
    0 ≤ fold left ∧ 0 ≤ fold right ∧ fold cross ≤ Real.sqrt (fold left*fold right) := by
  intro fold
  let value : Fin 3 → NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f :=
    fun i => if i = 0 then left else if i = 1 then right else cross
  let packed : NativeSourcePristineGraphRawReader (S := S) (Y := Fin 3 → ℂ) P p N K m hK hSize cipher reference T f :=
    fun bg full outside raw outTags unchecked tail s tags i =>
      (value i bg full outside raw outTags unchecked tail s tags : ℂ)
  let all := nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f packed
  have hCombined : cvqcPrivate3_rawCellCauchy all := by
    apply cvqcPrivate3_graphRawFold_rawCellCauchy
    intro bg full outside raw outTags unchecked tail s tags marks hSmall
    have hSmallCell := h bg full outside raw outTags unchecked tail s tags hSmall
    simpa only [packed,cvqcPrivate3_rawCellCauchy,value,Complex.ofReal_re,if_pos rfl,if_true,if_false,
      show (1 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide] using hSmallCell
  have hAt (i : Fin 3) : (all i).re = fold (value i) :=
    congrArg Complex.re (nativeSourcePristineGraphRawFold_map P p N K m hK hSize cipher reference t T f packed
      (LinearMap.proj i : (Fin 3 → ℂ) →ₗ[ℂ] ℂ))
  unfold cvqcPrivate3_rawCellCauchy at hCombined
  rw [hAt 0,hAt 1,hAt 2] at hCombined
  simpa only [value,if_pos rfl,if_true,if_false,show (1 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide] using hCombined

end QSampVerif.HNTest.NativeMeasurement

end


