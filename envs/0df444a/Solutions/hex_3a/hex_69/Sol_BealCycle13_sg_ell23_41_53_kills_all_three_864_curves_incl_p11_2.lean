-- Prove2me | solution 2 for BealCycle13.sg_ell23_41_53_kills_all_three_864_curves_incl_p11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:03.998946+00:00
-- url     : https://prove2.me/submissions/778b683b-32a8-4b93-bbd5-24308294dc6e

import Mathlib
import Definitions.hex_a8.hex_79.Def_BealCycle13_9DNBNQ

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle13
theorem solution :
    checkSGL864Kill 23 true = true ∧
    checkSGL864Kill 41 true = true ∧
    checkSGL864Kill 53 false = true ∧
    checkSGL864ABKill 53 true = true := by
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
