-- Prove2me | solution 2 for BealCycle17.wave12_6_8924_trillion_ledger
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:00.549609+00:00
-- url     : https://prove2.me/submissions/fa6c87ca-7ca1-47f2-a628-9a49516479f9

import Mathlib
import Definitions.hex_b9.hex_4e.Def_BealCycle17_9C492S

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle17
theorem solution :
    331049684444 + 133762271829 + 74815122619 + 340332256012 = 879959334904 ∧
    6012484134858 + 879959334904 = 6892443469762 ∧
    (3180 : Nat) ^ 11 < 2 ^ 128 ∧
    (180 : Nat) ^ 17 < 2 ^ 128 ∧
    (105 : Nat) ^ 19 < 2 ^ 128 ∧
    (10000000 : Nat) ^ 5 < 2 ^ 128 := by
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
