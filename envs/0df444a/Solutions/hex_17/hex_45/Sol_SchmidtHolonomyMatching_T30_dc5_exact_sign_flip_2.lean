-- Prove2me | solution 2 for SchmidtHolonomyMatching.T30_dc5_exact_sign_flip
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:45.88797+00:00
-- url     : https://prove2.me/submissions/d8a337e4-4552-4471-8349-c633aa222238

import Mathlib
theorem solution :
    (2 * 2 * 2 - 7 * (2 * 2) + 11 * 2 - 4 : Int) = -2 ∧
    (3 * 3 * 3 - 7 * (3 * 3) + 11 * 3 - 4 : Int) = -7 ∧
    (4 * 4 * 4 - 7 * (4 * 4) + 11 * 4 - 4 : Int) = -8 ∧
    (5 * 5 * 5 - 7 * (5 * 5) + 11 * 5 - 4 : Int) = 1 := by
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
