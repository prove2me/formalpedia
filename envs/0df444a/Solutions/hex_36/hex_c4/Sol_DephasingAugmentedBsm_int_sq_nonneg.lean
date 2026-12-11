-- Prove2me | solution 1 for DephasingAugmentedBsm.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:03:49.050187+00:00
-- url     : https://prove2.me/submissions/b0250f15-bb9d-4e49-aba0-c33badf0b1fc

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hsq : (-x) * (-x) = x * x := by grind
    rw [← hsq]; exact Int.mul_nonneg h' h'
