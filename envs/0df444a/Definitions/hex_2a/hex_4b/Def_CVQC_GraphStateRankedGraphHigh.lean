-- Prove2me | Definitions.hex_2a.hex_4b.Def_CVQC_GraphStateRankedGraphHigh
-- name    : CVQC_GraphStateRankedGraphHigh
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T05:37:17.799919+00:00
-- url     : https://prove2.me/theorems/2a4ba6ef-bd9b-57d4-b3dd-bcc8c997aa77
-- title:
--   Ranked graph high traces
-- statement:
--   The high-trace estimates on ranked preparation graphs and the handoff from four-fold preparation to padded CCZ input.
--
--   Formal source modules: [Lem_QSampVerif_ProtocolOriginalRankedGraphHigh](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphHigh.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphHighSum](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphHighSum.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphHigh.lean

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

import Definitions.hex_cc.hex_0e.Def_CVQC_Protocol_2800c19156


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphHigh


set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 14100

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev cvqcPrivate9_Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows

private theorem cvqcPrivate9_refMass_amplitude_nonnegative {L S O : Type*} [Fintype L] [DecidableEq L] [Fintype S] [Fintype O]
    (η : S → ℂ) (G : Matrix O (L × S) ℂ) : 0 ≤ refMass (liveReference L (amplitudeDensity η)) G := by
  have hΩ : (amplitudeDensity η).PosSemidef := Matrix.posSemidef_vecMulVec_self_star η
  exact (RCLike.nonneg_iff.mp ((liveReference_pos _ hΩ).mul_mul_conjTranspose_same G).trace_nonneg).1

private theorem cvqcPrivate9_rankColorWeighted_le {A B : Type*} [Fintype A] [Fintype B] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (f g : A → B → ℝ) (h : ∀ i j, f i j ≤ g i j) :
    a * (∑ i, b * ∑ j, f i j) ≤ a * (∑ i, b * ∑ j, g i j) :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h i j) hb) ha

/-- At a fixed original public raw/Pauli/angle/terminal record, the
ranked selected-resource trace on any one marked mode profile has
the original trap bound against one common normalized ciphertext
reference. Profiles are restricted inside the original uniform
rank and color sum. -/
theorem originalRankedPreparationGraphTrace_le {A S : Type*} [Fintype A] [Fintype S] [DecidableEq S]
    {K : ℕ} (P : Prover) (cap start : ℕ)
    (kind : PreparationTreeKind) (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (before after : List MBQCCopyPlan) (order : Bool)
    (baseRank : Equiv.Perm (Fin (kind.copies ell))) (baseColors : Fin (kind.copies ell) → Bool)
    (marks : Finset (Fin K)) (η : S → ℂ) (hη : bornWeight η = 1) (aux : Matrix S S ℂ) :
    let m := kind.copies ell
    let plans := originalRankedPreparationPlans kind v ell bits π before after order
    let base := plans baseRank baseColors
    let address := originalRankedPreparationCopy kind v ell bits π before after order baseRank baseColors
    let geom (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :=
      originalRankedPreparationPlans_geometry kind v ell bits π before after order baseRank r baseColors c
    ∀ (record : MBQCOriginalRankedGraphRecord P base S cap start)
      (u : MBQCOriginalRosterCoherentSide P.n base S 0)
      (w : ∀ r c, MBQCOriginalRosterCoherentSide P.n (plans r c) S 0)
      (selected : ∀ r c, A ↪ cvqcPrivate9_Rows (plans r c))
      (columns : ∀ r c, ∀ i : Fin (plans r c).length, 0 < (plans r c)[i].shape.columns)
      (active : Equiv.Perm (Fin m) → (Fin m → Bool) → Prop) [DecidablePred (Function.uncurry active)],
    (∀ r c, active r c → u.cipher = (w r c).cipher.submatrix id (mbqcOriginalRosterGeometryBasis (geom r c) S 0)) →
    (∀ r c, active r c → mbqcOriginalRosterGeometryCharacters (geom r c) 0 u.charge = (w r c).charge) →
    (∀ r c, (w r c).clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput (plans r c)) η) →
    (∀ r c i, i ∉ mbqcTouchedCopies (plans r c) marks → (w r c).charge i = 0) →
    let support := originalRankedPreparationDetectedSupport base address marks record.pauli
    let weight (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :=
      if active r c then (record.transport (geom r c)).selectedTrace (columns r c) (w r c) (selected r c) aux else 0
    let reference := record.referenceMass (columns baseRank baseColors) u (amplitudeDensity (aux *ᵥ η))
    (m.factorial : ℝ)⁻¹ * (∑ r, ((2 : ℝ)^m)⁻¹ * ∑ c, weight r c) ≤ reference * (3/4 : ℝ)^support.card := by
  intro m plans base address geom record u w selected columns active _ hCipher hCharacter hClear hCharge support weight reference
  let actual r c := record.transport (geom r c)
  have hRef : 0 ≤ reference := cvqcPrivate9_refMass_amplitude_nonnegative (aux *ᵥ η) (record.matrix
    (columns baseRank baseColors) (record.fixed u))
  let mass r c := reference * (actual r c).clearMass (w r c)
  have hWeight (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) : weight r c ≤ mass r c := by
    by_cases hActive : active r c
    · have hGeometry := record.referenceMass_geometry (geom r c) (columns baseRank baseColors) (columns r c)
        u (w r c) (hCipher r c hActive) (hCharacter r c hActive) (amplitudeDensity (aux *ᵥ η))
      have hTrace := (actual r c).selectedTrace_eq (columns r c) (w r c) (selected r c) aux η hη (hClear r c)
      change weight r c ≤ reference * (actual r c).clearMass (w r c)
      rw [show weight r c = (actual r c).selectedTrace (columns r c) (w r c) (selected r c) aux from if_pos hActive,
        hTrace,← hGeometry,mul_comm]
    · have hMass : 0 ≤ (actual r c).clearMass (w r c) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [show weight r c = 0 from if_neg hActive]
      exact mul_nonneg hRef hMass
  refine (cvqcPrivate9_rankColorWeighted_le (by positivity) (by positivity) weight mass hWeight).trans ?_
  exact originalRankedPreparationCoherentTrapBank_le kind v ell bits π before after order baseRank baseColors marks cap
    (fun j => nativePacketProverStep P (start+j)) record.raw η hη reference hRef record.pauli w
    (fun r c => (actual r c).angle) (fun r c => (actual r c).frames) hClear hCharge

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphHighSum


set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 13400

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev cvqcPrivate10_Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev cvqcPrivate10_Live (p : List MBQCCopyPlan) := ∀ i : Fin p.length, MBQCOriginalRosterCopyWords p 0 i

private theorem cvqcPrivate10_highTrace_sum_le {I J : Type*} [Fintype I] [Fintype J]
    (threshold : ℕ) (support : I → ℕ) (a : I → J → ℝ) (q : I → J → ℝ)
    (hQ : ∀ i j, 0 ≤ q i j) (hBound : ∀ i j, a i j ≤ q i j * (3/4 : ℝ)^support i) :
    (∑ i, ∑ j, if threshold ≤ support i then a i j else 0) ≤ (3/4 : ℝ)^threshold * ∑ i, ∑ j, q i j := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : threshold ≤ support i
  · rw [if_pos h,mul_comm]
    exact (hBound i j).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (hQ i j))
  · rw [if_neg h]
    exact mul_nonneg (pow_nonneg (by norm_num) _) (hQ i j)

/-- Above a detectable-support threshold, the physical original graph
trace in one ranked job is bounded by the exponential trap factor
times its input reference. The sum retains every original raw graph
reply, measured Pauli refinement and terminal prover reply. -/
theorem originalRankedPreparationGraphHighTrace_le {A S : Type*} [Fintype A] [Fintype S] [DecidableEq S]
    {K : ℕ} (P : Prover) (cap start : ℕ)
    (kind : PreparationTreeKind) (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (before after : List MBQCCopyPlan) (order : Bool)
    (baseRank : Equiv.Perm (Fin (kind.copies ell))) (baseColors : Fin (kind.copies ell) → Bool)
    (marks : Finset (Fin K)) (η : S → ℂ) (hη : bornWeight η = 1) (aux : Matrix S S ℂ) (threshold : ℕ) :
    let m := kind.copies ell
    let plans := originalRankedPreparationPlans kind v ell bits π before after order
    let base := plans baseRank baseColors
    let address := originalRankedPreparationCopy kind v ell bits π before after order baseRank baseColors
    let geom (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :=
      originalRankedPreparationPlans_geometry kind v ell bits π before after order baseRank r baseColors c
    ∀ (record : MBQCOriginalRankedGraphRecord P base S cap start)
      (u : MBQCOriginalRosterCoherentSide P.n base S 0)
      (w : ∀ r c, MBQCOriginalRosterCoherentSide P.n (plans r c) S 0)
      (selected : ∀ r c, A ↪ cvqcPrivate10_Rows (plans r c))
      (columns : ∀ r c, ∀ i : Fin (plans r c).length, 0 < (plans r c)[i].shape.columns)
      (active : Equiv.Perm (Fin m) → (Fin m → Bool) → Prop) [DecidablePred (Function.uncurry active)],
    (∀ r c, active r c → u.cipher = (w r c).cipher.submatrix id (mbqcOriginalRosterGeometryBasis (geom r c) S 0)) →
    (∀ r c, active r c → mbqcOriginalRosterGeometryCharacters (geom r c) 0 u.charge = (w r c).charge) →
    (∀ r c, (w r c).clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput (plans r c)) η) →
    (∀ r c i, i ∉ mbqcTouchedCopies (plans r c) marks → (w r c).charge i = 0) →
    let support (f : record.Hist) := originalRankedPreparationDetectedSupport base address marks
      (record.onHistory f record.terminal).pauli
    let weight (f : record.Hist) (t : record.Tail) (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :=
      if active r c then ((record.onHistory f t).transport (geom r c)).selectedTrace
        (columns r c) (w r c) (selected r c) aux else 0
    (∑ f : record.Hist, ∑ t : record.Tail, if threshold ≤ (support f).card then
      (m.factorial : ℝ)⁻¹ * (∑ r, ((2 : ℝ)^m)⁻¹ * ∑ c, weight f t r c) else 0) ≤
      (3/4 : ℝ)^threshold * refMass (liveReference (cvqcPrivate10_Live base) (amplitudeDensity (aux *ᵥ η))) u.cipher := by
  intro m plans base address geom record u w selected columns active _ hCipher hCharacter hClear hCharge support weight
  let Ω := amplitudeDensity (aux *ᵥ η)
  let inputRef (f : record.Hist) (t : record.Tail) := (record.onHistory f t).referenceMass
    (columns baseRank baseColors) u Ω
  let val (f : record.Hist) (t : record.Tail) :=
    (m.factorial : ℝ)⁻¹ * (∑ r, ((2 : ℝ)^m)⁻¹ * ∑ c, weight f t r c)
  have hΩ : Ω.PosSemidef := Matrix.posSemidef_vecMulVec_self_star (aux *ᵥ η)
  have hVal (f : record.Hist) (t : record.Tail) : val f t ≤ inputRef f t * (3/4 : ℝ)^(support f).card :=
    originalRankedPreparationGraphTrace_le P cap start kind v ell bits π before after order baseRank baseColors marks
      η hη aux (record.onHistory f t) u w selected columns active hCipher hCharacter hClear hCharge
  have hRef (f : record.Hist) (t : record.Tail) : 0 ≤ inputRef f t := by
    let a := record.onHistory f t
    let G := a.matrix (columns baseRank baseColors) (a.fixed u)
    exact (RCLike.nonneg_iff.mp ((liveReference_pos _ hΩ).mul_mul_conjTranspose_same G).trace_nonneg).1
  have hComplete : (∑ f : record.Hist, ∑ t : record.Tail, inputRef f t) =
      refMass (liveReference (cvqcPrivate10_Live base) Ω) u.cipher :=
    record.referenceMass_complete (columns baseRank baseColors) u Ω
  exact (cvqcPrivate10_highTrace_sum_le threshold (fun f => (support f).card) val inputRef hRef hVal).trans_eq
    (congrArg ((3/4 : ℝ)^threshold * ·) hComplete)

end

end QSampVerif.HNTest.NativeMeasurement

end


