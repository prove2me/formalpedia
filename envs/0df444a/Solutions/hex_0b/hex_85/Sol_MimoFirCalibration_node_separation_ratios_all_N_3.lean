-- Prove2me | solution 3 for MimoFirCalibration.node_separation_ratios_all_N
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:23.563149+00:00
-- url     : https://prove2.me/submissions/a2bff9ff-27b6-41f2-9835-e1bf8664acd2

import Mathlib
import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration
theorem solution (N : Nat) (hN : 7 ≤ N) :
    let S := (N + 5) / 3
    4 ≤ S ∧ 7 * S ≤ 4 * N ∧ 5 * S ≤ 4 * (2 * S - 3) := by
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
