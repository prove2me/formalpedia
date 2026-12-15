-- Prove2me | solution 1 for QLSSimOpt.lemma_7_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:28:50.961625+00:00
-- url     : https://prove2.me/submissions/3c76c87a-9895-474e-ae2f-22a50cea8fa9

import Mathlib
import Definitions.hex_34.hex_dd.Def_QLSSimOpt_Basic

open QAlgorithms Matrix

namespace QLSSimOpt.L71

open scoped Matrix.Norms.L2Operator

theorem specNorm_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : specNorm M = ‖M‖ := rfl

theorem act_norm_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (v : EuclideanSpace ℂ (Fin d)) :
    ‖act M v‖ ≤ ‖M‖ * ‖v‖ := Matrix.l2_opNorm_mulVec M v

theorem act_mul {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℂ) (v : EuclideanSpace ℂ (Fin d)) :
    act (M * N) v = act M (act N v) := by
  simp [act, Matrix.mulVec_mulVec]

theorem act_add {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℂ) (v : EuclideanSpace ℂ (Fin d)) :
    act (M + N) v = act M v + act N v := by
  simp [act, Matrix.add_mulVec]

theorem act_one {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) : act 1 v = v := by
  simp [act]

theorem normalized_diff {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖normalizedVec u - normalizedVec v‖ ≤ 2 * ‖u - v‖ / ‖u‖ := by
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  unfold normalizedVec
  have key : ((‖u‖⁻¹ : ℝ) : ℂ) • u - ((‖v‖⁻¹ : ℝ) : ℂ) • v =
      ((‖u‖⁻¹ : ℝ) : ℂ) • (u - v) + ((‖u‖⁻¹ - ‖v‖⁻¹ : ℝ) : ℂ) • v := by
    rw [smul_sub, Complex.ofReal_sub, sub_smul]; abel
  rw [key]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu')]
  have h1 : |‖u‖⁻¹ - ‖v‖⁻¹| * ‖v‖ = |‖v‖ - ‖u‖| / ‖u‖ := by
    rw [inv_sub_inv hu'.ne' hv'.ne', abs_div, abs_of_pos (mul_pos hu' hv')]
    field_simp
  rw [h1]
  have h2 : |‖v‖ - ‖u‖| ≤ ‖u - v‖ := by
    rw [norm_sub_rev u v]; exact abs_norm_sub_norm_le v u
  rw [inv_mul_eq_div, two_mul, add_div]
  gcongr

end QLSSimOpt.L71

open QAlgorithms Matrix in
theorem solution (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) (b : EuclideanSpace ℂ (Fin d)) (ρ : ℝ)
    (hA : IsUnit A) (hb : b ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h : specNorm A⁻¹ * specNorm (B - A) ≤ ρ) :
    IsUnit B ∧ specNorm B⁻¹ ≤ specNorm A⁻¹ / (1 - ρ) ∧
    ‖act A⁻¹ b‖ / (1 + ρ) ≤ ‖act B⁻¹ b‖ ∧ ‖act B⁻¹ b‖ ≤ ‖act A⁻¹ b‖ / (1 - ρ) ∧
    ‖normalizedVec (act B⁻¹ b) - normalizedVec (act A⁻¹ b)‖ ≤ 2 * ρ := by
  open scoped Matrix.Norms.L2Operator in
  open QLSSimOpt.L71 in
  rw [specNorm_eq, specNorm_eq] at h
  set E := B - A with hE
  have hAi : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hAi' : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hT : ‖-(A⁻¹ * E)‖ < 1 := by
    rw [norm_neg]; exact ((norm_mul_le _ _).trans h).trans_lt hρ1
  have hU : IsUnit (1 + A⁻¹ * E) := by
    have := (Units.oneSub (-(A⁻¹ * E)) hT).isUnit
    simpa [sub_eq_add_neg] using this
  have hBeq : B = A * (1 + A⁻¹ * E) := by
    rw [mul_add, mul_one, ← mul_assoc, hAi', one_mul, hE]; abel
  have hB : IsUnit B := by rw [hBeq]; exact hA.mul hU
  have hBi' : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB)
  have hBi : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB)
  have hinv2 : A⁻¹ = B⁻¹ + A⁻¹ * E * B⁻¹ := by
    have : A⁻¹ = A⁻¹ * B * B⁻¹ := by rw [mul_assoc, hBi', mul_one]
    conv_lhs => rw [this]
    rw [hE, mul_sub, sub_mul, hAi, one_mul]; abel
  have hinv : B⁻¹ = A⁻¹ - A⁻¹ * E * B⁻¹ := eq_sub_of_add_eq hinv2.symm
  have hρ' : 0 < 1 - ρ := by linarith
  refine ⟨hB, ?_, ?_⟩
  · rw [specNorm_eq, specNorm_eq, le_div_iff₀ hρ']
    have : ‖B⁻¹‖ ≤ ‖A⁻¹‖ + ρ * ‖B⁻¹‖ := by
      calc ‖B⁻¹‖ = ‖A⁻¹ - A⁻¹ * E * B⁻¹‖ := by rw [← hinv]
        _ ≤ ‖A⁻¹‖ + ‖A⁻¹ * E * B⁻¹‖ := norm_sub_le _ _
        _ ≤ ‖A⁻¹‖ + ρ * ‖B⁻¹‖ := by
          gcongr
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_mul_le _ _).trans h) (norm_nonneg _))
    nlinarith
  set u := act B⁻¹ b with hu
  set v := act A⁻¹ b with hv
  -- v = u + A⁻¹ E u
  have hvu : v = u + act (A⁻¹ * E) u := by
    rw [hv, hu, ← act_mul, ← act_add, ← hinv2]
  have hd : ‖v - u‖ ≤ ρ * ‖u‖ := by
    rw [hvu, add_sub_cancel_left]
    exact (act_norm_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_mul_le _ _).trans h) (norm_nonneg _))
  have hv0 : v ≠ 0 := by
    intro h0
    apply hb
    have : act A v = b := by rw [hv, ← act_mul, hAi', act_one]
    rw [← this, h0]; simp [act]
  have h1 : ‖v‖ ≤ (1 + ρ) * ‖u‖ := by
    have := norm_le_norm_add_norm_sub' v u
    linarith [norm_sub_rev v u]
  have h2 : ‖u‖ ≤ ‖v‖ + ρ * ‖u‖ := by
    have := norm_le_norm_add_norm_sub' u v
    rw [norm_sub_rev] at this; linarith
  have hu0 : u ≠ 0 := by
    intro h0; apply hv0; rw [← norm_eq_zero]
    rw [h0, norm_zero, mul_zero] at h1; exact le_antisymm h1 (norm_nonneg _)
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]; linarith
  · rw [le_div_iff₀ hρ']; linarith
  · refine (normalized_diff u v hu0 hv0).trans ?_
    rw [div_le_iff₀ hupos, norm_sub_rev]; linarith
