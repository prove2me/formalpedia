-- Prove2me | solution 2 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_O5_refutes_29_20
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:19.396503+00:00
-- url     : https://prove2.me/submissions/6349fee2-cbc2-4bbe-b516-c86dd6fe4c0b

import Mathlib
import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy
theorem solution :
    3 * 333 * 1000 + 1 * 1000 = 1000 * 1000 ∧
    4 * 12038967 * (3 - 1) * (1 * 1000 + 3 * 333) * (1 * 1000 + 3 * 1) =
      (12038967 + 4001009) * (
        3 * (1 * 1000 + 3 * 333) * (1 * 1000 + 3 * 1)
        + 3 * 333 * 3 * (3 - 1) * (1 * 1000 + 3 * 1)
        + 1 * 3 * (3 - 1) * (1 * 1000 + 3 * 333)) ∧
    (609131 : Nat) ^ 20 * 12038967 ^ 9 ≤ 4001009 ^ 9 * (10 ^ 6) ^ 20 ∧
    333 ^ 29 * (10 ^ 6) ^ 20 ≤ 203023 ^ 20 * 1000 ^ 29 ∧
    1 ^ 29 * (10 ^ 6) ^ 20 ≤ 45 ^ 20 * 1000 ^ 29 ∧
    3 * 203023 + 45 < 609131 := by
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
