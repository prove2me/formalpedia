-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T11:02:24.819483+00:00
-- url     : https://prove2.me/submissions/fa663243-07e9-4292-b022-70b4ded5fe8e

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (x : Int) : 0 ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by grind
  rw [h]
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hpos : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    have hrew : x * x = (-x) * (-x) := by grind
    omega
