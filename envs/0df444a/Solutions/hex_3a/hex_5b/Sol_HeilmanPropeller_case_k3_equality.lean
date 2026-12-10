-- Prove2me | solution 1 for HeilmanPropeller.case_k3_equality
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T18:48:12.41835+00:00
-- url     : https://prove2.me/submissions/552f6074-2a7d-47dc-96d0-39e8e497809d

import Mathlib
import Definitions.hex_46.hex_44.Def_GaussianPropeller
import Definitions.hex_e2.hex_3a.Def_PropK4_00
import Definitions.hex_b6.hex_f8.Def_PropK4_01
import Definitions.hex_c0.hex_b5.Def_PropK4_02
import Definitions.hex_9d.hex_83.Def_PropK4_03

open MeasureTheory ProbabilityTheory OAI.GaussianPropeller
open OAI.GaussianPropeller.Reduction
open scoped RealInnerProductSpace ENNReal NNReal

namespace K3Aux

theorem sectorScores_closed' (m : ℕ) (hm : 2 ≤ m) (i : Fin 3) :
    closedCell (sectorScores m hm).ofLp i = propeller m 3 i := by
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := hm
  have hscore : ∀ x : Space m,
      ⟪(sectorScores m hm).ofLp 0, x⟫ = 2 * Real.sqrt 3 * coord 0 x ∧
      ⟪(sectorScores m hm).ofLp 1, x⟫ = -Real.sqrt 3 * coord 0 x + 3 * coord 1 x ∧
      ⟪(sectorScores m hm).ofLp 2, x⟫ = -Real.sqrt 3 * coord 0 x - 3 * coord 1 x := by
    intro x
    simp [sectorScores, axis0, axis1, coord, hm0, hm1,
      inner_add_left, inner_sub_left, inner_smul_left, EuclideanSpace.inner_single_left]
  ext x
  obtain ⟨h0, h1, h2⟩ := hscore x
  fin_cases i <;>
    simp [closedCell, propeller, Fin.forall_fin_succ, h0, h1, h2, abs_le] <;>
    constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith

/-- Equilateral moments from equality in the three-cell bound. -/
theorem equilateral_of_eq {m : ℕ} (A : Fin 3 → Set (Space m)) (hA : IsPartition A)
    (hF : value A = 9 / (8 * Real.pi)) (hOpt : Optimal A) :
    ‖centroid (A 0)‖^2 = ‖centroid (A 1)‖^2 ∧ ‖centroid (A 0)‖^2 = ‖centroid (A 2)‖^2 ∧
    ⟪centroid (A 0), centroid (A 1)⟫ = -(1/2) * ‖centroid (A 0)‖^2 ∧
    ⟪centroid (A 0), centroid (A 2)⟫ = -(1/2) * ‖centroid (A 0)‖^2 ∧
    ⟪centroid (A 1), centroid (A 2)⟫ = -(1/2) * ‖centroid (A 0)‖^2 := by
  have hsum := sum_centroid_eq_zero hA
  have hsum3 : centroid (A 0) + centroid (A 1) + centroid (A 2) = 0 := by
    simpa [Fin.sum_univ_three] using hsum
  have hw : width (moments A) = value A :=
    OAI.GaussianPropeller.Reduction.width_moments_of_optimal hOpt
  have hw3 := OAI.GaussianPropeller.Reduction.width_three (moments A)
  rw [hF] at hw
  rw [hw] at hw3
  set a := centroid (A 0) with ha
  set b := centroid (A 1) with hb
  set c := centroid (A 2) with hc
  set x := ‖a - b‖ with hx
  set y := ‖a - c‖ with hy
  set z := ‖b - c‖ with hz
  have hval : ‖a‖^2 + ‖b‖^2 + ‖c‖^2 = 9 / (8 * Real.pi) := by
    have := hF
    simp only [value, Fin.sum_univ_three] at this
    exact this
  have hper : (x + y + z)^2 = 9 * (9 / (8 * Real.pi)) := by
    have hs : (2 * Real.sqrt (2 * Real.pi))^2 = 8 * Real.pi := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hsqrt : Real.sqrt (2 * Real.pi) > 0 := Real.sqrt_pos.mpr (by positivity)
    have hw3' : 9 / (8 * Real.pi) = (x + y + z) / (2 * Real.sqrt (2 * Real.pi)) := hw3
    have h1 : x + y + z = 9 / (8 * Real.pi) * (2 * Real.sqrt (2 * Real.pi)) := by
      rw [hw3']; field_simp
    rw [h1, mul_pow, hs]
    field_simp
  have hid : x^2 + y^2 + z^2 = 3 * (‖a‖^2 + ‖b‖^2 + ‖c‖^2) - ‖a + b + c‖^2 := by
    simp only [hx, hy, hz, norm_sub_sq_real, norm_add_sq_real, inner_add_left, inner_sub_left]
    ring
  rw [hsum3, norm_zero] at hid
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hid
  have hcs : (x + y + z)^2 ≤ 3 * (x^2 + y^2 + z^2) := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
  have hsum_sq : (x - y)^2 + (x - z)^2 + (y - z)^2 = 0 := by
    have h1 : (x + y + z)^2 = 3 * (x^2 + y^2 + z^2) := by rw [hper, hid, hval]; ring
    nlinarith only [h1]
  have heq1 : x = y := by
    have h1 := sq_nonneg (x - y)
    have h2 := sq_nonneg (x - z)
    have h3 := sq_nonneg (y - z)
    have : (x - y)^2 = 0 := by linarith only [hsum_sq, h1, h2, h3]
    simp only [sq_eq_zero_iff, sub_eq_zero] at this
    exact this
  have heq2 : x = z := by
    have h1 := sq_nonneg (x - y)
    have h2 := sq_nonneg (x - z)
    have h3 := sq_nonneg (y - z)
    have : (x - z)^2 = 0 := by linarith only [hsum_sq, h1, h2, h3]
    simp only [sq_eq_zero_iff, sub_eq_zero] at this
    exact this
  have hc0 : c = -(a + b) := by
    have h : c + (a + b) = 0 := by rw [← hsum3]; abel
    exact eq_neg_of_add_eq_zero_left h
  have hgram : ‖a‖^2 = ‖b‖^2 ∧ ‖a‖^2 = ‖c‖^2 ∧ ⟪a, b⟫ = -(1/2) * ‖a‖^2 := by
    have e1 : ‖a - b‖^2 = ‖a - c‖^2 := by rw [← hx, ← hy, heq1]
    have e2 : ‖a - b‖^2 = ‖b - c‖^2 := by rw [← hx, ← hz, heq2]
    simp only [norm_sub_sq_real, real_inner_self_eq_norm_sq] at e1 e2
    rw [hc0] at e1 e2
    simp only [norm_neg, norm_add_sq_real, inner_neg_right, inner_add_right, inner_add_left,
      inner_sub_left, inner_sub_right] at e1 e2
    have e1' : ⟪b, a⟫ = ⟪a, b⟫ := (real_inner_comm b a).symm
    have hba : ⟪a + b, a⟫ = ‖a‖^2 + ⟪b, a⟫ := by
      rw [inner_add_left, real_inner_self_eq_norm_sq]
    have hab2 : ⟪a + b, b⟫ = ⟪a, b⟫ + ‖b‖^2 := by
      rw [inner_add_left, real_inner_self_eq_norm_sq]
    have haa : ⟪a, a⟫ = ‖a‖^2 := real_inner_self_eq_norm_sq a
    have hbb : ⟪b, b⟫ = ‖b‖^2 := real_inner_self_eq_norm_sq b
    have hcc : ‖c‖^2 = ‖a‖^2 + 2 * ⟪a, b⟫ + ‖b‖^2 := by
      rw [hc0, norm_neg, norm_add_sq_real]
    constructor
    · linarith only [e1, e2, e1', hba, hab2, haa, hbb, hcc]
    constructor
    · linarith only [e1, e2, e1', hba, hab2, haa, hbb, hcc]
    · linarith only [e1, e2, e1', hba, hab2, haa, hbb, hcc]
  obtain ⟨h01, h02, h012⟩ := hgram
  refine ⟨h01, h02, h012, ?_, ?_⟩
  · have : ⟪a, c⟫ = ⟪a, -(a + b)⟫ := by rw [hc0]
    simp only [inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq] at this
    rw [this, h012]; ring
  · have : ⟪b, c⟫ = ⟪b, -(a + b)⟫ := by rw [hc0]
    simp only [inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq] at this
    have hba2 : ⟪b, a⟫ = ⟪a, b⟫ := (real_inner_comm b a).symm
    rw [this, hba2, h012, ← h01]; ring

theorem sector_gram (m : ℕ) (hm : 2 ≤ m) :
    (‖(sectorScores m hm).ofLp 0‖^2 = 12 ∧ ‖(sectorScores m hm).ofLp 1‖^2 = 12 ∧
     ‖(sectorScores m hm).ofLp 2‖^2 = 12) ∧
    ⟪(sectorScores m hm).ofLp 0, (sectorScores m hm).ofLp 1⟫ = -6 ∧
    ⟪(sectorScores m hm).ofLp 0, (sectorScores m hm).ofLp 2⟫ = -6 ∧
    ⟪(sectorScores m hm).ofLp 1, (sectorScores m hm).ofLp 2⟫ = -6 ∧
    (sectorScores m hm).ofLp 0 + (sectorScores m hm).ofLp 1 + (sectorScores m hm).ofLp 2 = 0 := by
  have h00 : ⟪axis0 m hm, axis0 m hm⟫ = 1 := by
    simp [axis0, EuclideanSpace.inner_single_left]
  have h11 : ⟪axis1 m hm, axis1 m hm⟫ = 1 := by
    simp [axis1, EuclideanSpace.inner_single_left]
  have h01 : ⟪axis0 m hm, axis1 m hm⟫ = 0 := by
    simp [axis0, axis1, EuclideanSpace.inner_single_left]
  have h10 : ⟪axis1 m hm, axis0 m hm⟫ = 0 := by
    simp [axis0, axis1, EuclideanSpace.inner_single_left]
  have hs3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hn (x : Space m) : ‖x‖^2 = ⟪x, x⟫ := (real_inner_self_eq_norm_sq x).symm
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [sectorScores, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_three, hn,
      inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, h00, h01, h10, h11, starRingEnd_apply, star_trivial]
  · nlinarith only [hs3]
  · nlinarith only [hs3]
  · nlinarith only [hs3]
  · nlinarith only [hs3]
  · nlinarith only [hs3]
  · nlinarith only [hs3]
  · show (sectorScores m hm).ofLp 0 + (sectorScores m hm).ofLp 1 + (sectorScores m hm).ofLp 2 = 0
    simp only [sectorScores, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_three]
    module

theorem extend_pair {m : ℕ} (hm : 2 ≤ m) (w : Fin m → Space m)
    (hw : ∀ i j : Fin m, i.val < 2 → j.val < 2 → i ≠ j → ⟪w i, w j⟫ = 0)
    (hn : ∀ i : Fin m, i.val < 2 → ‖w i‖ = 1) :
    ∃ b : OrthonormalBasis (Fin m) ℝ (Space m),
      b ⟨0, by omega⟩ = w ⟨0, by omega⟩ ∧ b ⟨1, by omega⟩ = w ⟨1, by omega⟩ := by
  have hcard : Module.finrank ℝ (Space m) = Fintype.card (Fin m) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  have horth : Orthonormal ℝ ({i : Fin m | i.val < 2}.domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    by_cases hij : i = j
    · subst hij
      simp [hn i hi]
    · have hne : (⟨i, hi⟩ : {x : Fin m // x.val < 2}) ≠ ⟨j, hj⟩ := by
        intro h; exact hij (by simpa using congrArg Subtype.val h)
      simp [hne, hw i j hi hj (fun h => hij h)]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨b, hb _ (by simp), hb _ (by simp)⟩

/-- det of a linear isometry equiv is ±1. -/
theorem det_isometry_abs {m : ℕ} (R : Space m ≃ₗᵢ[ℝ] Space m) :
    |LinearMap.det (R.toLinearEquiv : Space m →ₗ[ℝ] Space m)| = 1 := by
  have h1 : (R.toLinearEquiv : Space m →ₗ[ℝ] Space m).normDet = 1 :=
    LinearIsometry.normDet_eq_one R.toLinearIsometry
  rw [LinearMap.normDet_eq_norm_det, Real.norm_eq_abs] at h1
  exact h1

theorem neg_basis_det_equiv {m : ℕ} (b b' : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) (last : Fin m)
    (hfix : ∀ i, i ≠ last → b' i = b i) (hneg : b' last = -b last) :
    LinearMap.det ((b.equiv b' (Equiv.refl (Fin m))).toLinearEquiv :
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) = -1 := by
  classical
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis
      ((b.equiv b' (Equiv.refl (Fin m))).toLinearMap)
      = Matrix.diagonal (fun i => if i = last then (-1:ℝ) else 1) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.diagonal]
    have h1 : ((b.equiv b' (Equiv.refl (Fin m))).toLinearMap) (b.toBasis j) = b' j := by
      show (b.equiv b' (Equiv.refl (Fin m))) (b j) = b' j
      exact OrthonormalBasis.equiv_apply_basis b b' (Equiv.refl (Fin m)) j
    rw [h1]
    by_cases hj : j = last
    · rw [hj, hneg]
      by_cases hi : i = last
      · rw [hi]; simp [Module.Basis.repr_self]
      · rw [show b.toBasis.repr (-b last) i = - b.toBasis.repr (b last) i from by simp [map_neg]]
        simp [Module.Basis.repr_self, hi]
    · rw [hfix j hj]
      by_cases hi : i = j
      · rw [hi]; simp [Module.Basis.repr_self, hj]
      · simp [Module.Basis.repr_self, hi, hj]
  have hdet : LinearMap.det ((b.equiv b' (Equiv.refl (Fin m))).toLinearMap)
      = (Matrix.diagonal (fun i => if i = last then (-1:ℝ) else 1)).det := by
    rw [← LinearMap.det_toMatrix b.toBasis]
    congr 1
  rw [show ((b.equiv b' (Equiv.refl (Fin m))).toLinearEquiv : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
      = ((b.equiv b' (Equiv.refl (Fin m))).toLinearMap) from rfl] at *
  rw [hdet, Matrix.det_diagonal]
  rw [Finset.prod_eq_single last (fun i _ hi => by simp [hi]) (by simp)]
  simp


/-- The rotation transporting sector scores to a scaled equilateral triple. -/
theorem exists_rot_z {m : ℕ} (hm : 2 ≤ m) (z : Fin 3 → Space m)
    (hzz : ⟪z 0, z 0⟫ = ⟪z 1, z 1⟫ ∧ ⟪z 0, z 0⟫ = ⟪z 2, z 2⟫ ∧
      ⟪z 0, z 1⟫ = -(1/2) * ⟪z 0, z 0⟫ ∧ ⟪z 0, z 2⟫ = -(1/2) * ⟪z 0, z 0⟫ ∧
      ⟪z 1, z 2⟫ = -(1/2) * ⟪z 0, z 0⟫ ∧ z 0 + z 1 + z 2 = 0 ∧ z 0 ≠ 0) :
    ∃ R : Space m ≃ₗᵢ[ℝ] Space m, ∃ τ : Equiv.Perm (Fin 3),
      (∀ i, R ((sectorScores m hm).ofLp i) =
        (((Real.sqrt 12) / ‖z 0‖) • z (τ i))) ∧
      LinearMap.det (R.toLinearEquiv : Space m →ₗ[ℝ] Space m) = 1 := by
  obtain ⟨h01n, h02n, h01, h02, h12, hsum, hz0⟩ := hzz
  obtain ⟨⟨hs0, hs1, hs2⟩, hs01, hs02, hs12, hssum⟩ := sector_gram m hm
  have hznpos : 0 < ‖z 0‖ := norm_pos_iff.mpr hz0
  have hzn : ‖z 0‖ ≠ 0 := ne_of_gt hznpos
  have hs3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3pos : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h12eq : (Real.sqrt 12) = 2 * Real.sqrt 3 := by
    rw [show (12:ℝ) = 2^2 * 3 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  -- abbreviations for the two orthonormal pairs
  set u0 : Space m := (‖z 0‖⁻¹) • z 0 with hu0
  set u1 : Space m := ((Real.sqrt 3 * ‖z 0‖)⁻¹) • (z 0 + (2:ℝ) • z 1) with hu1
  have hz00 : ⟪z 0, z 0⟫ = ‖z 0‖^2 := real_inner_self_eq_norm_sq _
  have hu0n : ‖u0‖ = 1 := by
    rw [hu0, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hznpos), inv_mul_cancel₀ hzn]
  have hu1n : ‖u1‖ = 1 := by
    have hnorm : ‖z 0 + (2:ℝ) • z 1‖^2 = 3 * ‖z 0‖^2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have h11 : ⟪z 1, z 1⟫ = ‖z 0‖^2 := by rw [← h01n, hz00]
      rw [hz00] at h01
      simp only [inner_smul_right]
      have h11n : ‖z 1‖^2 = ‖z 0‖^2 := by rw [← real_inner_self_eq_norm_sq]; exact h11
      nlinarith only [h01, h11n]
    have hnorm' : ‖z 0 + (2:ℝ) • z 1‖ = Real.sqrt 3 * ‖z 0‖ := by
      have hsq : (Real.sqrt 3 * ‖z 0‖)^2 = 3 * ‖z 0‖^2 := by
        rw [mul_pow, hs3]
      have hnn : 0 ≤ ‖z 0 + (2:ℝ) • z 1‖ := norm_nonneg _
      have hnn2 : 0 ≤ Real.sqrt 3 * ‖z 0‖ := mul_nonneg hs3pos.le hznpos.le
      nlinarith only [hnorm, hsq, hnn, hnn2,
        sq_nonneg (‖z 0 + (2:ℝ) • z 1‖ - Real.sqrt 3 * ‖z 0‖),
        mul_nonneg hnn hnn2]
    rw [hu1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hs3pos hznpos)), hnorm']
    exact inv_mul_cancel₀ (mul_ne_zero (ne_of_gt hs3pos) hzn)
  have hu01 : ⟪u0, u1⟫ = 0 := by
    rw [hu0, hu1, inner_smul_left, inner_smul_right, inner_add_right, inner_smul_right, h01]
    rw [hz00] at h01
    field_simp
    nlinarith only [h01]
  -- axis orthonormality
  have hax0 : ‖axis0 m hm‖ = 1 := by simp [axis0]
  have hax1 : ‖axis1 m hm‖ = 1 := by simp [axis1]
  have hax01 : ⟪axis0 m hm, axis1 m hm⟫ = 0 := by
    simp [axis0, axis1, EuclideanSpace.inner_single_left]
  -- full families
  set wZ : Fin m → Space m := fun j =>
    if j = ⟨0, by omega⟩ then u0 else if j = ⟨1, by omega⟩ then u1 else 0 with hwZ
  set wS : Fin m → Space m := fun j =>
    if j = ⟨0, by omega⟩ then axis0 m hm else if j = ⟨1, by omega⟩ then axis1 m hm else 0 with hwS
  have hwZ_n : ∀ i : Fin m, i.val < 2 → ‖wZ i‖ = 1 := by
    intro i hi
    have hi01 : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
      have : i.val = 0 ∨ i.val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hi01 with hi0 | hi1
    · rw [hi0]; simp [hwZ, hu0n]
    · rw [hi1]
      have hne : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
      simp [hwZ, hne, hu1n]
  have hwZ_o : ∀ i j : Fin m, i.val < 2 → j.val < 2 → i ≠ j → ⟪wZ i, wZ j⟫ = 0 := by
    intro i j hi hj hij
    have hi01 : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
      have : i.val = 0 ∨ i.val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have hj01 : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
      have : j.val = 0 ∨ j.val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hi01 with hi0 | hi1 <;> rcases hj01 with hj0 | hj1
    · exact absurd (hi0.trans hj0.symm) hij
    · rw [hi0, hj1]
      have hne : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [hwZ, hne, hu01]
    · rw [hi1, hj0]
      have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [hwZ, hne, hu01, real_inner_comm u0 u1]
    · exact absurd (hi1.trans hj1.symm) hij
  have hwS_n : ∀ i : Fin m, i.val < 2 → ‖wS i‖ = 1 := by
    intro i hi
    have hi01 : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
      have : i.val = 0 ∨ i.val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hi01 with hi0 | hi1
    · rw [hi0]; simp [hwS, hax0]
    · rw [hi1]
      have hne : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
      simp [hwS, hne, hax1]
  have hwS_o : ∀ i j : Fin m, i.val < 2 → j.val < 2 → i ≠ j → ⟪wS i, wS j⟫ = 0 := by
    intro i j hi hj hij
    have hi01 : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
      have : i.val = 0 ∨ i.val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have hj01 : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
      have : j.val = 0 ∨ j.val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hi01 with hi0 | hi1 <;> rcases hj01 with hj0 | hj1
    · exact absurd (hi0.trans hj0.symm) hij
    · rw [hi0, hj1]
      have hne : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [hwS, hne, hax01]
    · rw [hi1, hj0]
      have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [hwS, hne, real_inner_comm (axis0 m hm) (axis1 m hm), hax01]
    · exact absurd (hi1.trans hj1.symm) hij
  obtain ⟨bS, hbS0, hbS1⟩ := extend_pair hm wS hwS_o hwS_n
  obtain ⟨bZ, hbZ0, hbZ1⟩ := extend_pair hm wZ hwZ_o hwZ_n
  -- candidate isometries
  set R0 : Space m ≃ₗᵢ[ℝ] Space m := bS.equiv bZ (Equiv.refl (Fin m)) with hR0
  have hR0map : ∀ i, R0 (bS i) = bZ i := fun i => by simp [hR0]
  have hscore : ∀ i, R0 ((sectorScores m hm).ofLp i) = ((Real.sqrt 12) / ‖z 0‖) • z i := by
    intro i
    -- sectorScores components in axis0/axis1, images R0(axis0)=u0, R0(axis1)=u1 via hbS, hbZ
    have hRax0 : R0 (axis0 m hm) = u0 := by
      have h1 : bS ⟨0, by omega⟩ = axis0 m hm := by rw [hbS0]; simp [hwS]
      have h2 : bZ ⟨0, by omega⟩ = u0 := by rw [hbZ0]; simp [hwZ]
      rw [← h1, hR0map, h2]
    have hRax1 : R0 (axis1 m hm) = u1 := by
      have h1 : bS ⟨1, by omega⟩ = axis1 m hm := by
        rw [hbS1]; have hne : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
        simp [hwS, hne]
      have h2 : bZ ⟨1, by omega⟩ = u1 := by
        rw [hbZ1]; have hne : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
        simp [hwZ, hne]
      rw [← h1, hR0map, h2]
    have hsec : ∀ j : Fin 3, (sectorScores m hm).ofLp j =
        ![ (2 * Real.sqrt 3) • axis0 m hm,
           (-Real.sqrt 3) • axis0 m hm + (3 : ℝ) • axis1 m hm,
           (-Real.sqrt 3) • axis0 m hm - (3 : ℝ) • axis1 m hm] j := fun j => rfl
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
      have hlt := i.isLt
      have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases hv with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rw [hsec i]
    rcases hi3 with hi | hi | hi <;> rw [hi]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, map_smul, map_add, map_sub]
      rw [hRax0, hu0, h12eq, smul_smul]
      congr 1
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, map_smul, map_add, map_sub]
      rw [hRax0, hRax1, hu0, hu1, h12eq]
      have hz2 : z 2 = -(z 0 + z 1) := by
        have h : z 2 + (z 0 + z 1) = 0 := by rw [← hsum]; abel
        exact eq_neg_of_add_eq_zero_left h
      have hcoef : (3:ℝ) * (Real.sqrt 3)⁻¹ = Real.sqrt 3 := by
        have h : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        field_simp
        linarith [h]
      have h1c : (3:ℝ) * (‖z 0‖⁻¹ * (Real.sqrt 3)⁻¹) = Real.sqrt 3 * ‖z 0‖⁻¹ := by
        linear_combination ‖z 0‖⁻¹ * hcoef
      have h2c : (3:ℝ) * (‖z 0‖⁻¹ * (Real.sqrt 3)⁻¹ * 2) = (2 * Real.sqrt 3) / ‖z 0‖ := by
        rw [div_eq_mul_inv]
        linear_combination 2 * h1c
      simp only [smul_smul, smul_add, mul_inv_rev]
      rw [h1c, h2c]
      module
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, map_smul, map_add, map_sub]
      rw [hRax0, hRax1, hu0, hu1, h12eq]
      have hz2 : z 2 = -(z 0 + z 1) := by
        have h : z 2 + (z 0 + z 1) = 0 := by rw [← hsum]; abel
        exact eq_neg_of_add_eq_zero_left h
      rw [hz2]
      have hcoef : (3:ℝ) * (Real.sqrt 3)⁻¹ = Real.sqrt 3 := by
        have h : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        field_simp
        linarith [h]
      have h1c : (3:ℝ) * (‖z 0‖⁻¹ * (Real.sqrt 3)⁻¹) = Real.sqrt 3 * ‖z 0‖⁻¹ := by
        linear_combination ‖z 0‖⁻¹ * hcoef
      have h2c : (3:ℝ) * (‖z 0‖⁻¹ * (Real.sqrt 3)⁻¹ * 2) = (2 * Real.sqrt 3) / ‖z 0‖ := by
        rw [div_eq_mul_inv]
        linear_combination 2 * h1c
      simp only [smul_smul, smul_add, smul_neg, mul_inv_rev]
      rw [h1c, h2c]
      module
  -- determinant ±1; flip last basis vector if needed
  have hdet0 : LinearMap.det (R0.toLinearEquiv : Space m →ₗ[ℝ] Space m) = 1 ∨
      LinearMap.det (R0.toLinearEquiv : Space m →ₗ[ℝ] Space m) = -1 := by
    have h := det_isometry_abs R0
    rw [abs_eq (by norm_num : (0:ℝ) ≤ 1)] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr h
  rcases hdet0 with hd | hd
  · exact ⟨R0, 1, by simpa using hscore, hd⟩
  · -- det = -1: compose with a reflection F of determinant -1.
    by_cases hm2 : m = 2
    · -- F negates axis1 (bS ⟨1⟩), fixes bS ⟨0⟩ = axis0; swaps sector scores 1 and 2.
      subst hm2
      set last1 : Fin 2 := ⟨1, by omega⟩ with hlast1
      set v : Fin 2 → Space 2 := fun i => if i = last1 then -bS i else bS i with hvdef
      have hv : ∀ i, v i = if i = last1 then -bS i else bS i := fun i => rfl
      have horth : Orthonormal ℝ v := by
        rw [orthonormal_iff_ite]
        intro i j
        have hb := bS.orthonormal
        rw [orthonormal_iff_ite] at hb
        by_cases hij : i = j
        · subst hij
          rw [hv i]
          by_cases h : i = last1 <;> simp [h, hb i i]
        · have h2 : ⟪bS i, bS j⟫ = 0 := by rw [hb i j]; simp [hij]
          rw [hv i, hv j]
          by_cases hi : i = last1
          · have hj : j ≠ last1 := fun h => hij (hi.trans h.symm)
            have h3 : ⟪bS last1, bS j⟫ = 0 := by rw [← hi]; exact h2
            simp only [hi, hj, ↓reduceIte, if_false, inner_neg_left]
            rw [h3]; simp [show last1 ≠ j from fun h => hj h.symm]
          · by_cases hj : j = last1
            · have h3 : ⟪bS i, bS last1⟫ = 0 := by rw [← hj]; exact h2
              simp only [hi, hj, ↓reduceIte, if_false, inner_neg_right]
              rw [h3]; simp [hij]
            · simp only [hi, hj, if_false, h2, hij]
      have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
        intro x _
        have hx : x ∈ Submodule.span ℝ (Set.range bS) := by
          have h : Submodule.span ℝ (Set.range bS) = ⊤ := by
            rw [← bS.toBasis.span_eq]; rfl
          rw [h]; exact Submodule.mem_top
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨i, rfl⟩ := hy
          by_cases h : i = last1
          · subst h
            have hv1 : v last1 = -bS last1 := by rw [hv last1]; simp
            have hmem : v last1 ∈ Submodule.span ℝ (Set.range v) :=
              Submodule.subset_span ⟨last1, rfl⟩
            rw [hv1] at hmem
            exact neg_mem_iff.mp hmem
          · have hv1 : v i = bS i := by rw [hv i]; simp [h]
            rw [← hv1]
            exact Submodule.subset_span ⟨i, rfl⟩
        | zero => exact Submodule.zero_mem _
        | add x y _ _ hx hy => exact Submodule.add_mem _ (hx Submodule.mem_top) (hy Submodule.mem_top)
        | smul a x _ hx => exact Submodule.smul_mem _ a (hx Submodule.mem_top)
      set bS' := OrthonormalBasis.mk horth hspan with hbS'
      have hbS'val : ∀ i, bS' i = v i := fun i => congrFun (OrthonormalBasis.coe_mk horth hspan) i
      set F : Space 2 ≃ₗᵢ[ℝ] Space 2 := bS.equiv bS' (Equiv.refl (Fin 2)) with hFdef
      set R1 : Space 2 ≃ₗᵢ[ℝ] Space 2 := F.trans R0 with hR1def
      have hFdet : LinearMap.det (F.toLinearEquiv : Space 2 →ₗ[ℝ] Space 2) = -1 := by
        rw [hFdef]
        apply neg_basis_det_equiv bS bS' last1
        · intro i hi
          rw [hbS'val i, hv i]
          simp [hi]
        · rw [hbS'val last1, hv last1]
          simp
      have hFfix0 : F (axis0 2 hm) = axis0 2 hm := by
        have h1 : bS ⟨0, by omega⟩ = axis0 2 hm := by
          have := hbS0; simp [hwS] at this ⊢; exact this
        have h2 : bS' ⟨0, by omega⟩ = bS ⟨0, by omega⟩ := by
          rw [hbS'val, hv (⟨0, by omega⟩ : Fin 2)]
          have hne : (⟨0, by omega⟩ : Fin 2) ≠ last1 := by
            intro h; have := congrArg Fin.val h; simp [hlast1] at this
          simp only [hne, ↓reduceIte]
        have h3 : (bS.equiv bS' (Equiv.refl (Fin 2))) (bS ⟨0, by omega⟩) = bS' ⟨0, by omega⟩ :=
          OrthonormalBasis.equiv_apply_basis bS bS' (Equiv.refl (Fin 2)) ⟨0, by omega⟩
        rw [hFdef]
        rw [← h1, h3, h2, h1]
      have hFneg1 : F (axis1 2 hm) = -axis1 2 hm := by
        have h1 : bS ⟨1, by omega⟩ = axis1 2 hm := by
          have := hbS1
          have hne : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          simp [hwS, hne] at this
          exact this
        have h2 : bS' ⟨1, by omega⟩ = -bS ⟨1, by omega⟩ := by
          rw [hbS'val]
          have heq : (⟨1, by omega⟩ : Fin 2) = last1 := rfl
          rw [hv, if_pos heq]
        have h3 : (bS.equiv bS' (Equiv.refl (Fin 2))) (bS ⟨1, by omega⟩) = bS' ⟨1, by omega⟩ :=
          OrthonormalBasis.equiv_apply_basis bS bS' (Equiv.refl (Fin 2)) ⟨1, by omega⟩
        rw [hFdef, ← h1, h3, h2, h1]
      -- R1 sends sector 0 to lam z0, sector 1 to lam z2, sector 2 to lam z1 (swap via Equiv.swap 1 2 composed? τ = swap)
      refine ⟨R1, Equiv.swap 1 2, ?_, ?_⟩
      · intro i
        have hsec : ∀ j : Fin 3, (sectorScores 2 hm).ofLp j =
            ![ (2 * Real.sqrt 3) • axis0 2 hm,
               (-Real.sqrt 3) • axis0 2 hm + (3 : ℝ) • axis1 2 hm,
               (-Real.sqrt 3) • axis0 2 hm - (3 : ℝ) • axis1 2 hm] j := fun j => rfl
        have hR0ax : ∀ j : Fin 3, True := fun j => trivial
        -- use hscore for s0,s2 images via F
        have hFs : ∀ j : Fin 3, F ((sectorScores 2 hm).ofLp j) =
            (sectorScores 2 hm).ofLp (Equiv.swap (1 : Fin 3) 2 j) := by
          intro j
          rw [hsec j, hsec (Equiv.swap (1 : Fin 3) 2 j)]
          have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by
            have hlt := j.isLt
            have hv1 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
            rcases hv1 with h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Fin.ext h))
          rcases hj3 with hj | hj | hj <;> rw [hj]
          · rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 3) ≠ 1) (by decide : (0:Fin 3) ≠ 2)]
            simp only [Matrix.cons_val_zero, map_smul, hFfix0]
          · rw [show Equiv.swap (1:Fin 3) 2 (1:Fin 3) = 2 from Equiv.swap_apply_left 1 2]
            have e1 : (![(2 * Real.sqrt 3) • axis0 2 hm, -Real.sqrt 3 • axis0 2 hm + (3:ℝ) • axis1 2 hm,
                -Real.sqrt 3 • axis0 2 hm - (3:ℝ) • axis1 2 hm] (1 : Fin 3))
                = -Real.sqrt 3 • axis0 2 hm + (3:ℝ) • axis1 2 hm := rfl
            have e2 : (![(2 * Real.sqrt 3) • axis0 2 hm, -Real.sqrt 3 • axis0 2 hm + (3:ℝ) • axis1 2 hm,
                -Real.sqrt 3 • axis0 2 hm - (3:ℝ) • axis1 2 hm] (2 : Fin 3))
                = -Real.sqrt 3 • axis0 2 hm - (3:ℝ) • axis1 2 hm := rfl
            rw [e1, e2, map_add, map_smul, map_smul, hFfix0, hFneg1]
            module
          · rw [show Equiv.swap (1:Fin 3) 2 (2:Fin 3) = 1 from Equiv.swap_apply_right 1 2]
            have e1 : (![(2 * Real.sqrt 3) • axis0 2 hm, -Real.sqrt 3 • axis0 2 hm + (3:ℝ) • axis1 2 hm,
                -Real.sqrt 3 • axis0 2 hm - (3:ℝ) • axis1 2 hm] (2 : Fin 3))
                = -Real.sqrt 3 • axis0 2 hm - (3:ℝ) • axis1 2 hm := rfl
            have e2 : (![(2 * Real.sqrt 3) • axis0 2 hm, -Real.sqrt 3 • axis0 2 hm + (3:ℝ) • axis1 2 hm,
                -Real.sqrt 3 • axis0 2 hm - (3:ℝ) • axis1 2 hm] (1 : Fin 3))
                = -Real.sqrt 3 • axis0 2 hm + (3:ℝ) • axis1 2 hm := rfl
            rw [e1, e2, map_sub, map_smul, map_smul, hFfix0, hFneg1]
            module
        show R1 ((sectorScores 2 hm).ofLp i) = _ • z (Equiv.swap 1 2 i)
        rw [hR1def]
        simp only [LinearIsometryEquiv.trans_apply]
        rw [hFs i]
        have := hscore (Equiv.swap (1 : Fin 3) 2 i)
        rw [this]
      · have hdettrans : LinearMap.det (R1.toLinearEquiv : Space 2 →ₗ[ℝ] Space 2)
            = LinearMap.det (F.toLinearEquiv : Space 2 →ₗ[ℝ] Space 2) *
              LinearMap.det (R0.toLinearEquiv : Space 2 →ₗ[ℝ] Space 2) := by
          rw [hR1def]
          show LinearMap.det ((F.trans R0).toLinearEquiv : Space 2 →ₗ[ℝ] Space 2) = _
          have h1 : ((F.trans R0).toLinearEquiv : Space 2 →ₗ[ℝ] Space 2)
              = (R0.toLinearEquiv : Space 2 →ₗ[ℝ] Space 2) ∘ₗ
                (F.toLinearEquiv : Space 2 →ₗ[ℝ] Space 2) := rfl
          rw [h1, LinearMap.det_comp, mul_comm]
        rw [hdettrans, hFdet, hd]
        norm_num
    · -- m ≥ 3: flip basis vector last = ⟨m-1⟩ (val ≥ 2), fixes axis0, axis1
      have hm3 : 3 ≤ m := by omega
      set last : Fin m := ⟨m - 1, by omega⟩ with hlast
      set v : Fin m → Space m := fun i => if i = last then -bS i else bS i with hvdef
      have hv : ∀ i, v i = if i = last then -bS i else bS i := fun i => rfl
      have horth : Orthonormal ℝ v := by
        rw [orthonormal_iff_ite]
        intro i j
        have hb := bS.orthonormal
        rw [orthonormal_iff_ite] at hb
        by_cases hij : i = j
        · subst hij
          rw [hv i]
          by_cases h : i = last <;> simp [h, hb i i]
        · have h2 : ⟪bS i, bS j⟫ = 0 := by rw [hb i j]; simp [hij]
          rw [hv i, hv j]
          by_cases hi : i = last
          · have hj : j ≠ last := fun h => hij (hi.trans h.symm)
            have h3 : ⟪bS last, bS j⟫ = 0 := by rw [← hi]; exact h2
            simp only [hi, hj, ↓reduceIte, if_false, inner_neg_left]
            rw [h3]; simp [show last ≠ j from fun h => hj h.symm]
          · by_cases hj : j = last
            · have h3 : ⟪bS i, bS last⟫ = 0 := by rw [← hj]; exact h2
              simp only [hi, hj, ↓reduceIte, if_false, inner_neg_right]
              rw [h3]; simp [hij]
            · simp only [hi, hj, if_false, h2, hij]
      have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
        intro x _
        have hx : x ∈ Submodule.span ℝ (Set.range bS) := by
          have h : Submodule.span ℝ (Set.range bS) = ⊤ := by
            rw [← bS.toBasis.span_eq]; rfl
          rw [h]; exact Submodule.mem_top
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨i, rfl⟩ := hy
          by_cases h : i = last
          · subst h
            have hv1 : v last = -bS last := by rw [hv last]; simp
            have hmem : v last ∈ Submodule.span ℝ (Set.range v) :=
              Submodule.subset_span ⟨last, rfl⟩
            rw [hv1] at hmem
            exact neg_mem_iff.mp hmem
          · have hv1 : v i = bS i := by rw [hv i]; simp [h]
            rw [← hv1]
            exact Submodule.subset_span ⟨i, rfl⟩
        | zero => exact Submodule.zero_mem _
        | add x y _ _ hx hy => exact Submodule.add_mem _ (hx Submodule.mem_top) (hy Submodule.mem_top)
        | smul a x _ hx => exact Submodule.smul_mem _ a (hx Submodule.mem_top)
      set bS' := OrthonormalBasis.mk horth hspan with hbS'
      have hbS'val : ∀ i, bS' i = v i := fun i => congrFun (OrthonormalBasis.coe_mk horth hspan) i
      set F : Space m ≃ₗᵢ[ℝ] Space m := bS.equiv bS' (Equiv.refl (Fin m)) with hFdef
      set R1 : Space m ≃ₗᵢ[ℝ] Space m := F.trans R0 with hR1def
      have hFdet : LinearMap.det (F.toLinearEquiv : Space m →ₗ[ℝ] Space m) = -1 := by
        rw [hFdef]
        apply neg_basis_det_equiv bS bS' last
        · intro i hi
          rw [hbS'val i, hv i]
          simp [hi]
        · rw [hbS'val last, hv last]
          simp
      have hlast0 : (⟨0, by omega⟩ : Fin m) ≠ last := by
        intro h; have := congrArg Fin.val h; simp [hlast] at this; omega
      have hlast1 : (⟨1, by omega⟩ : Fin m) ≠ last := by
        intro h; have := congrArg Fin.val h; simp [hlast] at this; omega
      have hbS0' : bS ⟨0, by omega⟩ = axis0 m hm := by
        have := hbS0; simp [hwS] at this ⊢; exact this
      have hbS1' : bS ⟨1, by omega⟩ = axis1 m hm := by
        have := hbS1
        have hne : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        simp [hwS, hne] at this
        exact this
      have hFfix0 : F (axis0 m hm) = axis0 m hm := by
        have h2 : bS' ⟨0, by omega⟩ = bS ⟨0, by omega⟩ := by
          rw [hbS'val, hv (⟨0, by omega⟩ : Fin m)]
          simp only [hlast0, ↓reduceIte]
        have h3 : (bS.equiv bS' (Equiv.refl (Fin m))) (bS ⟨0, by omega⟩) = bS' ⟨0, by omega⟩ :=
          OrthonormalBasis.equiv_apply_basis bS bS' (Equiv.refl (Fin m)) ⟨0, by omega⟩
        rw [hFdef, ← hbS0', h3, h2, hbS0']
      have hFfix1 : F (axis1 m hm) = axis1 m hm := by
        have h2 : bS' ⟨1, by omega⟩ = bS ⟨1, by omega⟩ := by
          rw [hbS'val, hv (⟨1, by omega⟩ : Fin m)]
          simp only [hlast1, ↓reduceIte]
        have h3 : (bS.equiv bS' (Equiv.refl (Fin m))) (bS ⟨1, by omega⟩) = bS' ⟨1, by omega⟩ :=
          OrthonormalBasis.equiv_apply_basis bS bS' (Equiv.refl (Fin m)) ⟨1, by omega⟩
        rw [hFdef, ← hbS1', h3, h2, hbS1']
      refine ⟨R1, 1, ?_, ?_⟩
      · intro i
        have hFs : F ((sectorScores m hm).ofLp i) = (sectorScores m hm).ofLp i := by
          have hsec : ∀ j : Fin 3, (sectorScores m hm).ofLp j =
              ![ (2 * Real.sqrt 3) • axis0 m hm,
                 (-Real.sqrt 3) • axis0 m hm + (3 : ℝ) • axis1 m hm,
                 (-Real.sqrt 3) • axis0 m hm - (3 : ℝ) • axis1 m hm] j := fun j => rfl
          rw [hsec i]
          have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
            have hlt := i.isLt
            have hv1 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
            rcases hv1 with h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Fin.ext h))
          rcases hi3 with hi | hi | hi <;> rw [hi]
          · have e0 : (![(2 * Real.sqrt 3) • axis0 m hm, -Real.sqrt 3 • axis0 m hm + (3:ℝ) • axis1 m hm,
                -Real.sqrt 3 • axis0 m hm - (3:ℝ) • axis1 m hm] (0 : Fin 3))
                = (2 * Real.sqrt 3) • axis0 m hm := rfl
            rw [e0, map_smul, hFfix0]
          · have e1 : (![(2 * Real.sqrt 3) • axis0 m hm, -Real.sqrt 3 • axis0 m hm + (3:ℝ) • axis1 m hm,
                -Real.sqrt 3 • axis0 m hm - (3:ℝ) • axis1 m hm] (1 : Fin 3))
                = -Real.sqrt 3 • axis0 m hm + (3:ℝ) • axis1 m hm := rfl
            rw [e1, map_add, map_smul, map_smul, hFfix0, hFfix1]
          · have e2 : (![(2 * Real.sqrt 3) • axis0 m hm, -Real.sqrt 3 • axis0 m hm + (3:ℝ) • axis1 m hm,
                -Real.sqrt 3 • axis0 m hm - (3:ℝ) • axis1 m hm] (2 : Fin 3))
                = -Real.sqrt 3 • axis0 m hm - (3:ℝ) • axis1 m hm := rfl
            rw [e2, map_sub, map_smul, map_smul, hFfix0, hFfix1]
        show R1 ((sectorScores m hm).ofLp i) = _ • z i
        rw [hR1def]
        simp only [LinearIsometryEquiv.trans_apply]
        rw [hFs]
        exact hscore i
      · have hdettrans : LinearMap.det (R1.toLinearEquiv : Space m →ₗ[ℝ] Space m)
            = LinearMap.det (F.toLinearEquiv : Space m →ₗ[ℝ] Space m) *
              LinearMap.det (R0.toLinearEquiv : Space m →ₗ[ℝ] Space m) := by
          rw [hR1def]
          show LinearMap.det ((F.trans R0).toLinearEquiv : Space m →ₗ[ℝ] Space m) = _
          have h1 : ((F.trans R0).toLinearEquiv : Space m →ₗ[ℝ] Space m)
              = (R0.toLinearEquiv : Space m →ₗ[ℝ] Space m) ∘ₗ
                (F.toLinearEquiv : Space m →ₗ[ℝ] Space m) := rfl
          rw [h1, LinearMap.det_comp, mul_comm]
        rw [hdettrans, hFdet, hd]
        norm_num

theorem closedCell_image {m : ℕ} (R : Space m ≃ₗᵢ[ℝ] Space m) (s z : Fin 3 → Space m)
    (lam : ℝ) (hlam : 0 < lam) (hR : ∀ i, R (s i) = lam • z i) (i : Fin 3) :
    R '' closedCell s i = closedCell z i := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    intro j
    have key : ∀ l : Fin 3, ⟪s l, x⟫ = lam * ⟪z l, R x⟫ := by
      intro l
      have e : ⟪R (s l), R x⟫ = lam * ⟪z l, R x⟫ := by
        rw [hR l, inner_smul_left]; simp [mul_comm]
      rwa [R.inner_map_map] at e
    have hxj := hx j
    rw [key j, key i] at hxj
    calc ⟪z j, R x⟫ = lam⁻¹ * (lam * ⟪z j, R x⟫) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hlam), one_mul]
      _ ≤ lam⁻¹ * (lam * ⟪z i, R x⟫) :=
          mul_le_mul_of_nonneg_left hxj (inv_pos.mpr hlam).le
      _ = ⟪z i, R x⟫ := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hlam), one_mul]
  · intro hy
    refine ⟨R.symm y, ?_, by simp⟩
    intro j
    have key : ∀ l : Fin 3, ⟪s l, R.symm y⟫ = lam * ⟪z l, y⟫ := by
      intro l
      have e2 : ⟪s l, R.symm y⟫ = ⟪R (s l), y⟫ := by
        rw [← R.inner_map_map (s l) (R.symm y)]; simp
      rw [e2, hR l, inner_smul_left]
      simp only [RCLike.conj_to_real, mul_comm lam]
    rw [key j, key i]
    exact mul_le_mul_of_nonneg_left (hy j) hlam.le

end K3Aux

namespace HeilmanPropeller

open MeasureTheory ProbabilityTheory

theorem case_k3_equality (A : Fin 3 → Set (Space 2)) (hA : IsPartition A)
    (hF : value A = 9 / (8 * Real.pi)) :
    ∃ (R : Space 2 ≃ₗᵢ[ℝ] Space 2) (σ : Equiv.Perm (Fin 3)),
      LinearMap.det (R.toLinearEquiv : Space 2 →ₗ[ℝ] Space 2) = 1 ∧
      ∀ i, A (σ i) =ᵐ[gaussian 2] R '' propeller 2 3 i := by
  classical
  have hOpt : Optimal A := ⟨hA, fun B hB => by rw [hF]; exact three_partition_bound hB⟩
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hne : ∀ i : Fin 3, gaussian 2 (A i) ≠ 0 := by
    intro i hi
    have hval2 : value (fun j : Fin 2 => A (i.succAbove j)) = 9 / (8 * Real.pi) := by
      rw [remove_null_value i hi]; exact hF
    have h1 := centroid_norm_sq_le (hA.1 (i.succAbove 0))
    have h2 := centroid_norm_sq_le (hA.1 (i.succAbove 1))
    have hsum : ‖centroid (A (i.succAbove 0))‖^2 + ‖centroid (A (i.succAbove 1))‖^2
        = 9 / (8 * Real.pi) := by
      have hh := hval2
      simp only [value, Fin.sum_univ_two] at hh
      exact hh
    have hle9 : (9:ℝ) / (8 * Real.pi) ≤ 1 / (2 * Real.pi) + 1 / (2 * Real.pi) := by
      rw [← hsum]; linarith only [h1, h2]
    have e : (1:ℝ) / (2 * Real.pi) + 1 / (2 * Real.pi) = 1 / Real.pi := by field_simp; ring
    rw [e] at hle9
    have hcon : (9:ℝ) ≤ 8 := by
      have hh : (9:ℝ) / (8 * Real.pi) ≤ 1 / Real.pi := hle9
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 8 * Real.pi)] at hh
      rw [div_mul_eq_mul_div, le_div_iff₀ hpi] at hh
      nlinarith only [hh, hpi]
    norm_num at hcon
  set z : Fin 3 → Space 2 := fun i => centroid (A i) with hz
  obtain ⟨hg1, hg2, hg01, hg02, hg12⟩ := K3Aux.equilateral_of_eq A hA hF hOpt
  have hzz : ⟪z 0, z 0⟫ = ⟪z 1, z 1⟫ ∧ ⟪z 0, z 0⟫ = ⟪z 2, z 2⟫ ∧
      ⟪z 0, z 1⟫ = -(1/2) * ⟪z 0, z 0⟫ ∧ ⟪z 0, z 2⟫ = -(1/2) * ⟪z 0, z 0⟫ ∧
      ⟪z 1, z 2⟫ = -(1/2) * ⟪z 0, z 0⟫ ∧ z 0 + z 1 + z 2 = 0 ∧ z 0 ≠ 0 := by
    have e00 : ⟪z 0, z 0⟫ = ‖z 0‖^2 := real_inner_self_eq_norm_sq _
    have e11 : ⟪z 1, z 1⟫ = ‖z 1‖^2 := real_inner_self_eq_norm_sq _
    have e22 : ⟪z 2, z 2⟫ = ‖z 2‖^2 := real_inner_self_eq_norm_sq _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e00, e11]; exact hg1
    · rw [e00, e22]; exact hg2
    · rw [e00]; exact hg01
    · rw [e00]; exact hg02
    · rw [e00]; exact hg12
    · have hs := sum_centroid_eq_zero hA
      simpa [Fin.sum_univ_three] using hs
    · intro h0
      have hv0 : value A = 0 := by
        have e0 : ‖centroid (A 0)‖^2 = 0 := by
          have hzz0 : z 0 = centroid (A 0) := rfl
          rw [h0] at hzz0; simp [← hzz0]
        have e1 : ‖centroid (A 1)‖^2 = 0 := by rw [← hg1]; exact e0
        have e2 : ‖centroid (A 2)‖^2 = 0 := by rw [← hg2]; exact e0
        simp only [value, Fin.sum_univ_three, e0, e1, e2]; norm_num
      rw [hF] at hv0
      have hp : (0:ℝ) < (9:ℝ) / (8 * Real.pi) := by positivity
      linarith only [hv0, hp]
  obtain ⟨R, τ, hR, hdet⟩ := K3Aux.exists_rot_z (m := 2) (by norm_num) z hzz
  have hz0ne : z 0 ≠ 0 := hzz.2.2.2.2.2.2
  have hnormpos : (0:ℝ) < ‖z 0‖ := norm_pos_iff.mpr hz0ne
  have hlampos : (0:ℝ) < (Real.sqrt 12) / ‖z 0‖ :=
    div_pos (Real.sqrt_pos.mpr (by norm_num)) hnormpos
  have hcell : ∀ i : Fin 3, A i =ᵐ[gaussian 2] closedCell z i := by
    intro i
    have hwin := optimal_winning_ae hOpt
    have hfwd : ∀ᵐ x ∂gaussian 2, x ∈ A i → x ∈ closedCell z i := by
      filter_upwards [hwin] with x hx hxA
      intro j
      have h1 : ⟪z i, x⟫ = scoreMax (fun j => centroid (A j)) x := hx i hxA
      have h2 := le_scoreMax (fun j => centroid (A j)) j x
      rw [← h1] at h2
      exact h2
    have hpart := hA.2
    -- tie sets are null: differences nonzero from Gram
    have hdiff : ∀ a b : Fin 3, a ≠ b → z a - z b ≠ 0 := by
      intro a b hab hab0
      have heq : z a = z b := sub_eq_zero.mp hab0
      have hp : (0:ℝ) < ‖z 0‖^2 := pow_pos hnormpos 2
      have hcases : a = 0 ∨ a = 1 ∨ a = 2 := by
        have hv : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by have := a.isLt; omega
        rcases hv with h|h|h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      have hbcases : b = 0 ∨ b = 1 ∨ b = 2 := by
        have hv : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by have := b.isLt; omega
        rcases hv with h|h|h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      have e00 : ⟪z 0, z 0⟫ = ‖z 0‖^2 := real_inner_self_eq_norm_sq _
      rcases hcases with rfl|rfl|rfl <;> rcases hbcases with rfl|rfl|rfl
      · exact hab rfl
      · have hg := hzz.2.2.1
        rw [heq] at hg
        have e2x : ⟪z 0, z 0⟫ = ‖z 0‖^2 := e00
        nlinarith only [hg, e00, hp, hzz.1, hzz.2.1]
      · have hg := hzz.2.2.2.1
        rw [heq] at hg
        have e2x : ⟪z 0, z 0⟫ = ‖z 0‖^2 := e00
        nlinarith only [hg, e00, hp, hzz.1, hzz.2.1]
      · have hg := hzz.2.2.1
        rw [← heq] at hg
        nlinarith only [hg, e00, hp, hzz.1, hzz.2.1]
      · exact hab rfl
      · have hg := hzz.2.2.2.2.1
        rw [heq] at hg
        have e11 : ⟪z 1, z 1⟫ = ⟪z 0, z 0⟫ := hzz.1.symm
        nlinarith only [hg, e00, e11, hp, hzz.1, hzz.2.1]
      · have hg := hzz.2.2.2.1
        rw [← heq] at hg
        nlinarith only [hg, e00, hp, hzz.1, hzz.2.1]
      · have hg := hzz.2.2.2.2.1
        rw [← heq] at hg
        have e22 : ⟪z 2, z 2⟫ = ⟪z 0, z 0⟫ := hzz.2.1.symm
        nlinarith only [hg, e00, e22, hp, hzz.1, hzz.2.1]
      · exact hab rfl
    have htie : ∀ᵐ x ∂gaussian 2, ∀ a b : Fin 3, a ≠ b → ⟪z a, x⟫ ≠ ⟪z b, x⟫ := by
      have hpair : ∀ a b : Fin 3, a ≠ b →
          ∀ᵐ x ∂gaussian 2, ⟪z a - z b, x⟫ ≠ 0 := by
        intro a b hab
        rw [ae_iff]
        have hnull := gaussian_hyperplane_null (z a - z b) (hdiff a b hab) (0:ℝ)
        have hset : {x : Space 2 | ¬⟪z a - z b, x⟫ ≠ 0} = {x : Space 2 | inner ℝ (z a - z b) x = 0} := by
          ext x; simp
        rw [hset]; exact hnull
      filter_upwards [hpair 0 1 (by decide), hpair 0 2 (by decide), hpair 1 2 (by decide),
        hpair 1 0 (by decide), hpair 2 0 (by decide), hpair 2 1 (by decide)] with x h01 h02 h12 h10 h20 h21 a b hab heq
      have hd : ⟪z a - z b, x⟫ = 0 := by rw [inner_sub_left, heq, sub_self]
      fin_cases a <;> fin_cases b <;> simp_all
    -- backward direction
    have hbwd : ∀ᵐ x ∂gaussian 2, x ∈ closedCell z i → x ∈ A i := by
      filter_upwards [hpart, htie, hwin] with x hxpart hxtie hxwin hxcell
      obtain ⟨j, hjA, hjuniq⟩ := hxpart
      by_contra hxnot
      have hji : j ≠ i := fun h => hxnot (h ▸ hjA)
      have hle1 : ⟪z j, x⟫ ≤ ⟪z i, x⟫ := hxcell j
      have hge : ⟪z i, x⟫ ≤ ⟪z j, x⟫ := by
        have h1 : ⟪z j, x⟫ = scoreMax (fun j => centroid (A j)) x := hxwin j hjA
        have h2 := le_scoreMax (fun j => centroid (A j)) i x
        rw [← h1] at h2; exact h2
      exact hxtie j i hji (le_antisymm hle1 hge)
    unfold Filter.EventuallyEq
    filter_upwards [hfwd, hbwd] with x h1 h2
    exact propext ⟨fun hx => h1 hx, fun hx => h2 hx⟩
  refine ⟨R, τ, hdet, ?_⟩
  intro i
  have h1 := hcell (τ i)
  have h2 : closedCell z (τ i) = closedCell (fun j => z (τ j)) i := by
    ext x
    simp only [closedCell, Set.mem_setOf_eq]
    constructor
    · intro h j
      have := h (τ j)
      exact this
    · intro h j
      have hj : j = τ (τ.symm j) := (Equiv.apply_symm_apply τ j).symm
      conv_lhs => rw [hj]
      exact h (τ.symm j)
  have h3 := K3Aux.closedCell_image (m := 2) R ((sectorScores 2 (by norm_num)).ofLp)
    (fun j => z (τ j)) ((Real.sqrt 12) / ‖z 0‖) hlampos hR i
  have h4 : closedCell ((sectorScores 2 (by norm_num)).ofLp) i = propeller 2 3 i :=
    K3Aux.sectorScores_closed' 2 (by norm_num) i
  exact h1.trans ((Filter.EventuallyEq.of_eq h2).trans
    ((Filter.EventuallyEq.of_eq h3.symm).trans (Filter.EventuallyEq.of_eq (by rw [h4]))))

end HeilmanPropeller

theorem solution (A : Fin 3 → Set (Space 2)) (hA : IsPartition A)
    (hF : value A = 9 / (8 * Real.pi)) :
    ∃ (R : Space 2 ≃ₗᵢ[ℝ] Space 2) (σ : Equiv.Perm (Fin 3)),
      LinearMap.det (R.toLinearEquiv : Space 2 →ₗ[ℝ] Space 2) = 1 ∧
      ∀ i, A (σ i) =ᵐ[gaussian 2] R '' propeller 2 3 i :=
  HeilmanPropeller.case_k3_equality A hA hF
