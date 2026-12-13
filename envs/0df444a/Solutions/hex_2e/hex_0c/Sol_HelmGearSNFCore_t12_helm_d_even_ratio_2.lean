-- Prove2me | solution 2 for HelmGearSNFCore.t12_helm_d_even_ratio
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:19:08.73108+00:00
-- url     : https://prove2.me/submissions/1ed5c59a-15e0-4527-b4a3-c1c53bc44af0

import Mathlib
import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore
theorem solution (n : Nat) : 3 * n = n + 2 * n := by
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
