-- Prove2me | solution 3 for PathJoinMonoid.T12_missing_E22_realized_at_depth_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:31.309985+00:00
-- url     : https://prove2.me/submissions/a1de090a-cc3b-4f28-8eb4-2c3ea1372f84

import Mathlib
import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid
theorem solution :
    mul ⟨0, 0, 1, 0⟩ ⟨0, -1, 0, 0⟩ = ⟨0, 0, 0, -1⟩ ∧
    mul ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩ = ⟨0, 0, 0, 1⟩ := by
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
