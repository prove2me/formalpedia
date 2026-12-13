-- Prove2me | solution 2 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_O7_refutes_8_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:18.05762+00:00
-- url     : https://prove2.me/submissions/38faba9f-41ef-4c56-8d16-2b06e0580ed9

import Mathlib
import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy
theorem solution :
    5 * 999 * 1000 + 1 * 5000 = 5000 * 1000 ∧
    4 * 12030977 * (5 - 2) * (2 * 5000 + 5 * 999) * (2 * 1000 + 5 * 1) =
      (12030977 + 2400211) * (
        5 * (2 * 5000 + 5 * 999) * (2 * 1000 + 5 * 1)
        + 5 * 999 * 5 * (5 - 2) * (2 * 1000 + 5 * 1)
        + 1 * 5 * (5 - 2) * (2 * 5000 + 5 * 999)) ∧
    (380162 : Nat) ^ 5 * 12030977 ^ 3 ≤ 2400211 ^ 3 * (10 ^ 6) ^ 5 ∧
    999 ^ 8 * (10 ^ 6) ^ 5 ≤ 76025 ^ 5 * 5000 ^ 8 ∧
    1 ^ 8 * (10 ^ 6) ^ 5 ≤ 16 ^ 5 * 1000 ^ 8 ∧
    5 * 76025 + 16 < 380162 := by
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
