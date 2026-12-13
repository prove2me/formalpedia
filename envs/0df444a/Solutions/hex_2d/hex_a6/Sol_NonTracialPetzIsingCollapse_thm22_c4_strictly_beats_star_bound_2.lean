-- Prove2me | solution 2 for NonTracialPetzIsingCollapse.thm22_c4_strictly_beats_star_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:39:11.443197+00:00
-- url     : https://prove2.me/submissions/7a88389f-1f8f-4fe7-ab80-ac5d8ca98aa1

import Mathlib
import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse
theorem solution :
    (2 : Int) * 3 > 4 ∧ 2 * 3 = 3 * 2 ∧ 4 * 3 = 2 * 6 := by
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
