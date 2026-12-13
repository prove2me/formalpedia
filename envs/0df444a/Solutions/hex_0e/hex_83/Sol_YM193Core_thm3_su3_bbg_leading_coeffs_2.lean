-- Prove2me | solution 2 for YM193Core.thm3_su3_bbg_leading_coeffs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:39.492224+00:00
-- url     : https://prove2.me/submissions/95e71f96-5003-4963-ae82-fb00d53a6189

import Mathlib
theorem solution :
    (2 * 2 = (2 * 1 * 1) * (2 * 1 * 1))
    ∧ (3 * (2 * 6) = (6 * 1 * 1) * (6 * 1 * 1))
    ∧ (6 * (2 * 2) = (2 * 1 * 1) * (6 * 2 * 1))
    ∧ (24 * (2 * 6) = (6 * 1 * 1) * (24 * 2 * 1)) := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
