-- Prove2me | solution 1 for ExtremalPolynomialGeometry.int_sq_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:34:35.022+00:00
-- url     : https://prove2.me/submissions/82c2d340-dbd6-4ed4-8a25-2e24d4dc2e76

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem solution (x : Int) : x ^ 2 = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact hx
    · by_cases hp : 0 < x
      · have hpos : 0 < x * x := Int.mul_pos hp hp
        have hsq : x ^ 2 = x * x := by grind
        omega
      · have hneg : 0 < -x := by omega
        have hpos : 0 < (-x) * (-x) := Int.mul_pos hneg hneg
        have hsq : x ^ 2 = (-x) * (-x) := by grind
        omega
  · intro h; rw [h]; rfl
