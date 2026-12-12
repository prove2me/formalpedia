-- Prove2me | solution 1 for ExtremalPolynomialGeometry.chebParFrob_odd_closed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:38:16.043041+00:00
-- url     : https://prove2.me/submissions/a3cf2b26-a89c-43dc-a35e-ba7e952c4328

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT
import Theorems.hex_95.hex_cf.Thm_ExtremalPolynomialGeometry_chebParW4_closed

open ExtremalPolynomialGeometry

theorem solution :
    ∀ m : Nat,
      let n : Int := 2 * (m : Int) + 1
      180 * (chebParFrob (2 * m + 1) : Int)
        = (n + 1) ^ 2 * (9 * n ^ 6 + 54 * n ^ 5 + 131 * n ^ 4 + 164 * n ^ 3 - 43 * n ^ 2 - 270 * n + 135)
  | 0 => by decide
  | m + 1 => by
    have ih := solution m
    have hw := chebParW4_closed (2 * m + 1) (by omega)
    have hidx : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [hidx]; simp only [chebParFrob]; push_cast at ih hw ⊢; grind
