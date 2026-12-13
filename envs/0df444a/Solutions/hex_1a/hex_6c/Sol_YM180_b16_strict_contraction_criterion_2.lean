-- Prove2me | solution 2 for YM180.b16_strict_contraction_criterion
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:29.635128+00:00
-- url     : https://prove2.me/submissions/99789af2-f715-4097-ab07-15749ff6ae42

import Mathlib
theorem solution (cs cd th42 D : Nat)
    (h_tot : (4 * cs + 47 * cd + 9 * th42) + (4 * cs + 29 * cd) < D) :
    4 * cs + 47 * cd + 9 * th42 < D - (4 * cs + 29 * cd) := by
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
