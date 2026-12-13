-- Prove2me | solution 2 for OV87.global_min_order_delta_le_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:40:26.390165+00:00
-- url     : https://prove2.me/submissions/2dd6560b-2896-40d6-bf06-7622e6c72197

import Mathlib
import Definitions.hex_dd.hex_68.Def_OV87

open OV87
theorem solution (n Δ : Nat) (hn : n ≤ 13) (hΔ : Δ ≥ 8) :
    (3 * Δ) / 2 + 1 > n - 2 := by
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
