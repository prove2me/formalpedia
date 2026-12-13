-- Prove2me | solution 2 for TreeCoverHarmonicSharp.distortion_3alpha_tight
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:37.215391+00:00
-- url     : https://prove2.me/submissions/0b6f8dc5-cae9-478a-bcad-bbe3657ff364

import Mathlib
import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp
theorem solution (α : Nat) (hα : 1 ≤ α) :
    1 ≤ 1 ∧ 1 ≤ α * 1 ∧ 2 ≤ α * 2 ∧ 1 ≤ α * 1 + α * 2 ∧
    α * 1 ≤ α * 1 ∧ α * 2 ≤ α * 2 ∧ α * 1 + α * 2 = 3 * α * 1 := by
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
