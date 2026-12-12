-- Prove2me | solution 1 for ExtremalPolynomialGeometry.legendre_markov_trace_induction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:36:01.232016+00:00
-- url     : https://prove2.me/submissions/d0b047d1-63c2-4383-be5b-c1484b844b23

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem solution :
    ∀ n : Nat, 2 * legTrace2 n = n * (n + 1) ^ 2 * (n + 2)
  | 0 => rfl
  | n + 1 => by
    have ih := solution n
    simp only [legTrace2]
    grind
