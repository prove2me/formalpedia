-- Prove2me | solution 1 for ExtremalPolynomialGeometry.chebParRayleigh_closed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:37:42.641391+00:00
-- url     : https://prove2.me/submissions/1bad6e0e-cab6-401b-b19d-ffca029007b7

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT
import Theorems.hex_95.hex_cf.Thm_ExtremalPolynomialGeometry_chebParW4_closed

open ExtremalPolynomialGeometry

theorem solution :
    ∀ n : Nat, 1 ≤ n →
      315 * (chebParRayleigh n : Int)
        = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2)
          * ((n : Int) ^ 2 + 2 * (n : Int) + 4)
          * (7 * (n : Int) ^ 4 + 28 * (n : Int) ^ 3 + 4 * (n : Int) ^ 2 - 48 * (n : Int) + 24)
  | 0, h => by omega
  | 1, _ => by decide
  | 2, _ => by decide
  | n + 3, _ => by
    have ih := solution (n + 1) (by omega)
    have hw := chebParW4_closed (n + 1) (by omega)
    simp only [chebParRayleigh]; push_cast; grind
