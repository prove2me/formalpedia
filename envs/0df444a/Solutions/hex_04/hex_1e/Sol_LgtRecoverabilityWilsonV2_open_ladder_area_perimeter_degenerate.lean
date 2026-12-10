-- Prove2me | solution 1 for LgtRecoverabilityWilsonV2.open_ladder_area_perimeter_degenerate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:09:08.75229+00:00
-- url     : https://prove2.me/submissions/c48f92e0-f185-487e-9517-a4e17f8951ad

import Mathlib
theorem solution (R : Nat) :
    let area := R
    let perim := 2 * R + 2
    perim = 2 * area + 2 := by
  intro area perim
  rfl
