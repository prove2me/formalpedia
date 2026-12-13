-- Prove2me | solution 2 for F141CayleySymAltSNF.bs5_exact_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:57.496916+00:00
-- url     : https://prove2.me/submissions/ce6eab99-ddfa-47a4-ba38-4af5365173a0

import Mathlib
theorem solution :
    (5 * (5 - 1) : Int) / 2 = 10 ∧
    (2 + 8 + 1 + 109 : Int) = 120 ∧
    (5 * 4 : Int) = 20 := by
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
