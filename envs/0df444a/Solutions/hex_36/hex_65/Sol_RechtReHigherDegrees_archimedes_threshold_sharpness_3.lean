-- Prove2me | solution 3 for RechtReHigherDegrees.archimedes_threshold_sharpness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:16.196358+00:00
-- url     : https://prove2.me/submissions/3bf01529-a6f1-4702-a722-07298baf5611

import Mathlib
import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2
theorem solution :
    (2 : Int) * 7 * 7 * 4 < 22 * 22 ∧ 22 * 22 < 2 * 7 * 7 * 5 ∧
    (7 : Int) * 7 * 19 < 2 * 22 * 22 ∧ 2 * 22 * 22 < 7 * 7 * 20 := by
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
