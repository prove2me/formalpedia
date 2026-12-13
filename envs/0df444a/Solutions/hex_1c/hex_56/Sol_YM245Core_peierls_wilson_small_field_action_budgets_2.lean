-- Prove2me | solution 2 for YM245Core.peierls_wilson_small_field_action_budgets
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:41:02.688059+00:00
-- url     : https://prove2.me/submissions/04e6299c-e19f-4dfb-8cdd-e2e11ad3b9bf

import Mathlib
import Definitions.hex_58.hex_cf.Def_Core_8APBST

open YM245Core
theorem solution :
    2 * 6 * 8 = 96 ∧
    3 * 32 * 9 = 2 * 432 ∧
    4 * 3 = 12 ∧
    4 * 8 = 32 := by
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
