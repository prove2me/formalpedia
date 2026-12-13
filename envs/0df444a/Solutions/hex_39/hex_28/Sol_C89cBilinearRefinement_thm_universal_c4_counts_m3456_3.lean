-- Prove2me | solution 3 for C89cBilinearRefinement.thm_universal_c4_counts_m3456
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:13.0795+00:00
-- url     : https://prove2.me/submissions/964197c7-22cd-482c-920e-a899122c59d1

import Mathlib
import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement
theorem solution :
    (3 * 2 ^ (3 * 3 - 5) = 48 ∧ (2 ^ (3 - 2) - 1) ^ 2 * 2 ^ (3 - 1) = 4) ∧
    (3 * 2 ^ (3 * 4 - 5) = 384 ∧ (2 ^ (4 - 2) - 1) ^ 2 * 2 ^ (4 - 1) = 72) ∧
    (3 * 2 ^ (3 * 5 - 5) = 3072 ∧ (2 ^ (5 - 2) - 1) ^ 2 * 2 ^ (5 - 1) = 784) ∧
    (3 * 2 ^ (3 * 6 - 5) = 24576 ∧ (2 ^ (6 - 2) - 1) ^ 2 * 2 ^ (6 - 1) = 7200) := by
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
