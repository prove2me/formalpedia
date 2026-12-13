-- Prove2me | solution 2 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_O4_refutes_13_10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:20.868584+00:00
-- url     : https://prove2.me/submissions/bc751446-2c8f-4535-bfdd-3500dea794b5

import Mathlib
import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy
theorem solution :
    2 * 4999 * 5000 + 1 * 10000 = 10000 * 5000 ∧
    4 * 25023329 * (4 - 1) * (1 * 10000 + 4 * 4999) * (1 * 5000 + 4 * 1) =
      (25023329 + 12501667) * (
        4 * (1 * 10000 + 4 * 4999) * (1 * 5000 + 4 * 1)
        + 2 * 4999 * 4 * (4 - 1) * (1 * 5000 + 4 * 1)
        + 1 * 4 * (4 - 1) * (1 * 10000 + 4 * 4999)) ∧
    (8120576 : Nat) ^ 10 * 25023329 ^ 3 ≤ 12501667 ^ 3 * (10 ^ 7) ^ 10 ∧
    4999 ^ 13 * (10 ^ 7) ^ 10 ≤ 4060207 ^ 10 * 10000 ^ 13 ∧
    1 ^ 13 * (10 ^ 7) ^ 10 ≤ 156 ^ 10 * 5000 ^ 13 ∧
    2 * 4060207 + 156 < 8120576 := by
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
