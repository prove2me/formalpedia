-- Prove2me | solution 1 for YM247.d4_quarter_square_minimal_area
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:21:17.371979+00:00
-- url     : https://prove2.me/submissions/1167a9be-b441-432b-923f-93379d47f3da

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247
theorem solution (L R T : Nat) (hR : 2 * R ≤ L) (hT : 2 * T ≤ L) :
    16 * (R * T) ≤ 16 * (L * L) := by
  have := Nat.mul_le_mul (show R ≤ L by omega) (show T ≤ L by omega)
  omega
