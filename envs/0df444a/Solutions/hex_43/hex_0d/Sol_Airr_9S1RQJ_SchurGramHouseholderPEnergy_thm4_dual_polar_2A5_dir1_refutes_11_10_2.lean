-- Prove2me | solution 2 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm4_dual_polar_2A5_dir1_refutes_11_10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:51.006488+00:00
-- url     : https://prove2.me/submissions/1a038624-9c8b-4bc8-8526-93742bdad214

import Mathlib
import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy
theorem solution :
    (610343 : Nat) ^ 10 ≤ 42 ^ 11 * 10000 ^ 10 ∧
    (112115 : Nat) ^ 10 ≤ 9 ^ 11 * 10000 ^ 10 ∧
    2 * 3 ^ 11 * 10000 ^ 10 ≤ 35887 ^ 10 ∧
    2 * 21 ^ 11 * 10000 ^ 10 ≤ 305172 ^ 10 ∧
    616 * 35887 + 22 * 305172 < 1 * 610343 + 252 * 112115 := by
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
