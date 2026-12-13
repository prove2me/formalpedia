-- Prove2me | solution 2 for NonAbelianFourierCoxeterRicci.crystallographic_order5_and_double_cover
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:18.361963+00:00
-- url     : https://prove2.me/submissions/48d7593c-1dab-469e-9430-8aa3312b082e

import Mathlib
import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci
theorem solution (m n : Nat) (hm : 5 ≤ m) (hn : 3 ≤ n) :
    (2 ^ 2 < m ∧ 2 ^ 2 < 2 * n) ∧
    (3 ≤ 2 ^ 2 ∧ 4 ≤ 2 ^ 2 ∧ 2 ^ 2 < 2 * 3 ∧ 2 ^ 2 < 2 * 4) ∧
    (8 ≤ 2 ^ 4 ∧ 2 ^ 4 < 24 ∧ 2 ^ 4 < 48 ∧ 2 ^ 4 < 120) := by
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
