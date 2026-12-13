-- Prove2me | solution 2 for StabilizerChromaticChasm.grm332_averaging_and_separation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:22.975483+00:00
-- url     : https://prove2.me/submissions/bbde49e3-b691-4f0c-a397-69a25709b4f5

import Mathlib
import Definitions.hex_a5.hex_3a.Def_StabilizerChromaticChasm_9W7RZK

open StabilizerChromaticChasm
theorem solution :
    (13 * 243) / 14 = 225 ∧
    (9 * 225 : Nat) < 2187 ∧ 2187 ≤ 10 * 225 ∧
    243 * 25 = 225 * 27 := by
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
