-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:18:34.912634+00:00
-- url     : https://prove2.me/submissions/c27f5803-9068-4c49-b07b-e80f67860b05

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem solution (x : Int) : 0 ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by grind
  rw [h]
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hpos : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    have hrew : x * x = (-x) * (-x) := by grind
    omega
