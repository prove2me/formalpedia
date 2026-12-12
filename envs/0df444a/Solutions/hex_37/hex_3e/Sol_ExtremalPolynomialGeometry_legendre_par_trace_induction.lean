-- Prove2me | solution 1 for ExtremalPolynomialGeometry.legendre_par_trace_induction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:38:43.84923+00:00
-- url     : https://prove2.me/submissions/26c08a88-ca40-47dc-b730-6217163962d5

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT
import Theorems.hex_94.hex_a6.Thm_ExtremalPolynomialGeometry_chebParFrob_even_closed
import Theorems.hex_3f.hex_1d.Thm_ExtremalPolynomialGeometry_chebParFrob_odd_closed
import Theorems.hex_06.hex_82.Thm_ExtremalPolynomialGeometry_chebParRayleigh_closed
import Theorems.hex_95.hex_cf.Thm_ExtremalPolynomialGeometry_chebParW4_closed
import Theorems.hex_00.hex_7d.Thm_ExtremalPolynomialGeometry_legParTrace2_closed

open ExtremalPolynomialGeometry

theorem solution :
    (∀ n : Nat, 4 * legParTrace2 n = n * (n + 1) * (n + 2) * (n + 3)) ∧
    (∀ n : Nat, 1 ≤ n →
      30 * (chebParW4 n : Int)
        = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2) * (3 * (n : Int) ^ 2 + 6 * (n : Int) - 4)) ∧
    (∀ n : Nat, 1 ≤ n →
      315 * (chebParRayleigh n : Int)
        = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2)
          * ((n : Int) ^ 2 + 2 * (n : Int) + 4)
          * (7 * (n : Int) ^ 4 + 28 * (n : Int) ^ 3 + 4 * (n : Int) ^ 2 - 48 * (n : Int) + 24)) ∧
    (∀ m : Nat, 1 ≤ m →
      let n : Int := 2 * (m : Int)
      180 * (chebParFrob (2 * m) : Int)
        = n ^ 2 * (n + 2) ^ 2 * (9 * n ^ 4 + 36 * n ^ 3 + 68 * n ^ 2 + 64 * n - 112)) ∧
    (∀ m : Nat,
      let n : Int := 2 * (m : Int) + 1
      180 * (chebParFrob (2 * m + 1) : Int)
        = (n + 1) ^ 2 * (9 * n ^ 6 + 54 * n ^ 5 + 131 * n ^ 4 + 164 * n ^ 3 - 43 * n ^ 2 - 270 * n + 135)) :=
  ⟨legParTrace2_closed, chebParW4_closed, chebParRayleigh_closed, chebParFrob_even_closed, chebParFrob_odd_closed⟩
