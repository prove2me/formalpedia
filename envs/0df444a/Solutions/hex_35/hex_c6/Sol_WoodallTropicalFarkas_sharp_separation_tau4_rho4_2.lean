-- Prove2me | solution 2 for WoodallTropicalFarkas.sharp_separation_tau4_rho4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:57.631365+00:00
-- url     : https://prove2.me/submissions/6073d276-7cb1-4d5c-9598-d0b46db39859

import Mathlib
import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas
theorem solution :
    let phi : Int :=
      3
      + (0 * 6 + 1 * 4 + 2 * 6 + 3 * 4)
      - (0 * 5 + 1 * 3 + 2 * 5 + 3 * 3)
      - (0 + 3 + (1 + 4) + (0 + 0 + 3))
    phi = -2 := by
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
