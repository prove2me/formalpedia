-- Prove2me | solution 1 for SmallAngleCliffT.eq_43
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T08:07:23.539672+00:00
-- url     : https://prove2.me/submissions/eaf60821-5518-437a-88d9-c9230d2d45b2

import Definitions.hex_48.hex_a3.Def_SmallAngleCliffT_Coefficients

open SmallAngleCliffT

set_option autoImplicit false

theorem solution (θ φ r : ℝ) (hθ : 0 < θ) (hθφ : θ < φ) (hφ : φ < Real.pi / 4)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    lam θ r φ = quasiP θ r φ + cI θ r φ - 2 * cX θ r φ - cZ θ r φ ∧
    lam θ r φ = tanAlpha r φ * Real.sin (2 * θ) + Real.cos (2 * θ) ∧
    tanAlpha r φ = (1 - (r * Real.cos φ) ^ 2) / ((r * Real.cos φ) * (r * Real.sin φ)) ∧
    cZ θ r φ = Real.sin θ ^ 2 - Real.sin φ ^ 2 * Real.sin (2 * θ) / Real.sin (2 * φ) ∧
    cZ θ r φ = Real.sin θ ^ 2 * (1 - Real.tan φ / Real.tan θ) ∧
    cZ θ r φ < 0 := by
  have hφ_pos : 0 < φ := hθ.trans hθφ
  have hφ_half : φ < Real.pi / 2 := by linarith [Real.pi_pos]
  have hsinθ : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hsinφ : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ_pos (by linarith [Real.pi_pos])
  have hcosθ : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθφ.trans hφ_half⟩
  have hcosφ : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ_half⟩
  have hsin2θ : 0 < Real.sin (2 * θ) := by rw [Real.sin_two_mul]; positivity
  have hsin2φ : 0 < Real.sin (2 * φ) := by rw [Real.sin_two_mul]; positivity
  have htanθ : 0 < Real.tan θ := by rw [Real.tan_eq_sin_div_cos]; positivity
  have htan : Real.tan θ < Real.tan φ :=
    Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hθ.le hφ_half hθφ
  have htanφ : 0 < Real.tan φ := htanθ.trans htan
  have hp : 0 ≤ quasiP θ r φ := by unfold quasiP; positivity
  have hp_cancel : quasiP θ r φ * r ^ 2 = Real.sin (2 * θ) / Real.sin (2 * φ) := by
    unfold quasiP
    field_simp [hr.ne', hsin2φ.ne']
  have hcI_eq : cI θ r φ = Real.cos θ ^ 2 * (1 - Real.tan θ / Real.tan φ) := by
    rw [cI, hp_cancel, Real.sin_two_mul θ, Real.sin_two_mul φ]
    simp only [Real.tan_eq_sin_div_cos]
    field_simp [hsinφ.ne', hcosθ.ne', hcosφ.ne']
  have hcI : 0 ≤ cI θ r φ := by
    rw [hcI_eq]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ((div_lt_one htanφ).2 htan).le)
  have hcX : cX θ r φ ≤ 0 := by
    have hr_sq_le : r ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
    exact mul_nonpos_of_nonneg_of_nonpos hp
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr_sq_le) (by norm_num))
  have hcZ_sin : cZ θ r φ =
      Real.sin θ ^ 2 - Real.sin φ ^ 2 * Real.sin (2 * θ) / Real.sin (2 * φ) := by
    rw [cZ, hp_cancel]
    ring
  have hcZ_tan : cZ θ r φ = Real.sin θ ^ 2 * (1 - Real.tan φ / Real.tan θ) := by
    rw [hcZ_sin, Real.sin_two_mul θ, Real.sin_two_mul φ]
    simp only [Real.tan_eq_sin_div_cos]
    field_simp [hsinθ.ne', hsinφ.ne', hcosθ.ne', hcosφ.ne']
  have hcZ : cZ θ r φ < 0 := by
    rw [hcZ_tan]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr ((one_lt_div htanθ).2 htan))
  have hlam : lam θ r φ = quasiP θ r φ + cI θ r φ - 2 * cX θ r φ - cZ θ r φ := by
    rw [lam, abs_of_nonneg hp, abs_of_nonneg hcI, abs_of_nonpos hcX, abs_of_neg hcZ]
    ring
  refine ⟨hlam, ?_, ?_, hcZ_sin, hcZ_tan, hcZ⟩
  · rw [hlam, cI, cX, cZ, quasiP, tanAlpha, Real.cos_two_mul θ, Real.cos_two_mul φ,
      Real.sin_sq θ, Real.sin_sq φ]
    field_simp [hr.ne', hsin2φ.ne']
    ring
  · rw [tanAlpha, Real.cos_two_mul φ, Real.sin_two_mul φ]
    field_simp [hr.ne', hsinφ.ne', hcosφ.ne']
    ring
