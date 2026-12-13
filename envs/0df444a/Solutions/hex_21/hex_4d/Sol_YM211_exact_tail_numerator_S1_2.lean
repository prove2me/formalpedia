-- Prove2me | solution 2 for YM211.exact_tail_numerator_S1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:41:39.176621+00:00
-- url     : https://prove2.me/submissions/0976c649-3eb4-492f-a516-f7ce936f2755

import Mathlib
import Definitions.hex_13.hex_3d.Def_Core_95B96Y

open YM211
theorem solution :
    (3 * 1 = 3) ∧
    (15 = 9 + 6) ∧
    (9 + 24 = 30 + 3) ∧
    (15 + 12 = 3 + 24) := by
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
