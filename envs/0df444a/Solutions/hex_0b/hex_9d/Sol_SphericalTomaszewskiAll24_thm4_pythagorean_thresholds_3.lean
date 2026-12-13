-- Prove2me | solution 3 for SphericalTomaszewskiAll24.thm4_pythagorean_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:30.71347+00:00
-- url     : https://prove2.me/submissions/6ebbdfec-2d18-4f55-8b08-d19483f23318

import Mathlib
import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24
theorem solution :
    (160 * 160 + 231 * 231 = 281 * 281) ∧
    (104 * 104 + 153 * 153 = 185 * 185) ∧
    (281 - 160 = 11 * 11 ∧ 281 + 160 = 21 * 21 ∧ 231 = 11 * 21) ∧
    (185 - 104 = 9 * 9 ∧ 185 + 104 = 17 * 17 ∧ 153 = 9 * 17) := by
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
