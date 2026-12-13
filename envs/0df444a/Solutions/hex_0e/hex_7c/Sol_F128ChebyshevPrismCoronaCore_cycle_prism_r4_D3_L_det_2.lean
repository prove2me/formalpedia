-- Prove2me | solution 2 for F128ChebyshevPrismCoronaCore.cycle_prism_r4_D3_L_det
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:51.541869+00:00
-- url     : https://prove2.me/submissions/c9e1550f-b7c0-4783-a9f8-7bd42765cf75

import Mathlib
import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore
theorem solution :
    let d := (3 : Int)
    let y := d
    let b00 := d + chebS y 1
    let b01 := -(chebS y 2 + 1)
    let b11 := chebS y 3
    b00 * b11 - b01 * b01 = 45 := by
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
