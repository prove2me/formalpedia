-- Prove2me | solution 2 for YM245Core.d4_combinatorial_bochner_weitzenbock_explicit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:27.054031+00:00
-- url     : https://prove2.me/submissions/1446c65e-077b-452b-bac2-279c6a19cd33

import Mathlib
import Definitions.hex_58.hex_cf.Def_Core_8APBST

open YM245Core
theorem solution :
    unorderedPosPairs.length = 66 ∧
    (filterL (fun p => intEq (dot4 p.1 p.2) (-1)) unorderedPosPairs).length = 16 ∧
    (filterL (fun p => intEq (dot4 p.1 p.2) 1) unorderedPosPairs).length = 32 ∧
    (filterL (fun p => intEq (dot4 p.1 p.2) 0) unorderedPosPairs).length = 18 ∧
    allL (fun p => Nat.beq (countApexes p.1 p.2) 4)
      (filterL (fun p => intEq (dot4 p.1 p.2) 0) unorderedPosPairs) = true ∧
    48 * 2 = 32 * 3 ∧
    18 * 16 = 32 * 9 ∧
    2 * 3 + 9 = 15 ∧
    3 * 15 = 5 * 9 ∧
    2 * (16 * 4 + 6 * 8) = 224 ∧
    (4 + 6) * 4 = 40 := by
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
