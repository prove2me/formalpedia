-- Prove2me | solution 1 for ExtremalPolynomialGeometry.legParTrace2_closed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:38:32.5435+00:00
-- url     : https://prove2.me/submissions/4cdb1fe8-5af7-4794-8b5c-1f7a5ca2fb11

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem solution :
    ∀ n : Nat, 4 * legParTrace2 n = n * (n + 1) * (n + 2) * (n + 3)
  | 0 => rfl
  | 1 => by decide
  | n + 2 => by
    have hprev := solution n
    simp only [legParTrace2]; grind
