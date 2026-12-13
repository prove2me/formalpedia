-- Prove2me | solution 3 for WignerRenyiHermite.t31_d5_d7_state_mana_brackets
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:00.082487+00:00
-- url     : https://prove2.me/submissions/c3e702ba-e9bf-401e-a011-256d9533cda3

import Mathlib
import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr
theorem solution :
    (24494897 : Int) * 24494897 < 6 * 10000000 * 10000000 ∧
    6 * 10000000 * 10000000 < (24494898 : Int) * 24494898 ∧
    5 * 21595910 < 10000000 + 4 * 24494897 ∧
    10000000 + 4 * 24494898 < 5 * 21595920 ∧
    (14142135 : Int) * 14142135 < 2 * 10000000 * 10000000 ∧
    2 * 10000000 * 10000000 < (14142136 : Int) * 14142136 ∧
    7 * 25672230 < 10000000 + 12 * 14142135 ∧
    10000000 + 12 * 14142136 < 7 * 25672240 := by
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
