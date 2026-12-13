-- Prove2me | solution 3 for LgtRecoverabilityWilsonV2.cylinder_open_x_no_backwrap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:22.029288+00:00
-- url     : https://prove2.me/submissions/8bf38e2b-9f50-4bcd-9911-e58b54bebc61

import Mathlib
import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2
theorem solution (Lx w : Nat) (hLx : 5 ≤ Lx) (hw1 : 1 ≤ w) (hw3 : w ≤ 3) :
    0 < 1 ∧ 1 + w < Lx ∧ (1 + w) + 1 ≤ Lx := by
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
