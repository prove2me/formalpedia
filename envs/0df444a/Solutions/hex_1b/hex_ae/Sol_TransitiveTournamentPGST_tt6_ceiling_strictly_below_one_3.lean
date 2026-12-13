-- Prove2me | solution 3 for TransitiveTournamentPGST.tt6_ceiling_strictly_below_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:51.644528+00:00
-- url     : https://prove2.me/submissions/ba96d32a-5557-4193-91f4-2e27df8116f1

import Mathlib
import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST
theorem solution :
    (43 * 43 * 129 : Nat) < (1536 - 789) * (1536 - 789) ∧
    (43 * 43 * 129 : Nat) < (1290 - 789) * (1290 - 789) := by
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
