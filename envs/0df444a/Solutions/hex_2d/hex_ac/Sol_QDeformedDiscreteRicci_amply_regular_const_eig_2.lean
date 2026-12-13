-- Prove2me | solution 2 for QDeformedDiscreteRicci.amply_regular_const_eig
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:56.247223+00:00
-- url     : https://prove2.me/submissions/f4532ba2-0fe7-46dc-ab2c-0ac14b399259

import Mathlib
theorem solution (k a1 b1 : Int) (hb : b1 = k - 1 - a1) :
    (2 * k + a1) - 4 * a1 + 2 * k - 4 * b1 = 4 + a1 := by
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
