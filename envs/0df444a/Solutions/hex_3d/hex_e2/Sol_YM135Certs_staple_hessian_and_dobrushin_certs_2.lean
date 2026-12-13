-- Prove2me | solution 2 for YM135Certs.staple_hessian_and_dobrushin_certs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:30.515515+00:00
-- url     : https://prove2.me/submissions/b61d52d1-27eb-49be-8cfb-c83324d16935

import Mathlib
theorem solution :
    (28 * 7 == 14 * 14) = true ∧
    (6 * 1 == 3 * 2) = true ∧
    (6 * 2 == 3 * 4) = true ∧
    (6 * 3 == 3 * 6) = true ∧
    (6 * 9 == 3 * 18) = true := by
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
