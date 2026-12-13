-- Prove2me | solution 2 for YM194Core.thm4_top11_irrep_dims_su11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:53.474274+00:00
-- url     : https://prove2.me/submissions/d04d0c2e-859b-49dd-99b6-be3fab6df314

import Mathlib
theorem solution :
    (55 * 11 = 594 + 11)
    ∧ (55 * 11 = 440 + 165)
    ∧ (66 * 11 = 715 + 11)
    ∧ (66 * 11 = 286 + 440)
    ∧ (165 * 11 = 1760 + 55)
    ∧ (165 * 11 = 1485 + 330)
    ∧ (55 * 55 = 2904 + 120 + 1)
    ∧ (440 * 11 = 4719 + 55 + 66)
    ∧ (66 * 55 = 3510 + 120)
    ∧ (330 * 11 = 3465 + 165)
    ∧ (330 * 11 = 3168 + 462) := by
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
