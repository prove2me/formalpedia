-- Prove2me | solution 2 for WoodallTropicalFarkas.tait_parity_odd_cycle_rainbow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:38.917508+00:00
-- url     : https://prove2.me/submissions/15dcf523-9ff9-49ff-b02a-c61d7e5f6c2d

import Mathlib
import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas
theorem solution (e1 e2 e3 : Nat)
    (h12 : e1 % 2 = e2 % 2)
    (h23 : e2 % 2 = e3 % 2)
    (hodd : (e1 + e2 + e3) % 2 = 1) :
    e1 >= 1 /\ e2 >= 1 /\ e3 >= 1 := by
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
