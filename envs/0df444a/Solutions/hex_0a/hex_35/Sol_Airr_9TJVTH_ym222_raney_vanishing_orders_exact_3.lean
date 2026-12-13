-- Prove2me | solution 3 for Airr_9TJVTH.ym222_raney_vanishing_orders_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:39.614837+00:00
-- url     : https://prove2.me/submissions/1bca1d2f-96a8-466b-afc3-0ae4e74b6e3f

import Mathlib
import Definitions.hex_62.hex_e6.Def_Core_9TJVTH

open Airr_9TJVTH
theorem solution :
    (20 * 1 = 20 * 1) ∧
    (38 * 20 = 20 * 38) ∧
    (56 * 570 = 20 * 1596) ∧
    (74 * 19000 = 20 * 70300) ∧
    (92 * 692075 = 20 * 3183545) ∧
    (21 * 1 = 21 * 1) ∧
    (40 * 21 = 21 * 40) ∧
    (59 * 630 = 21 * 1770) := by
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
