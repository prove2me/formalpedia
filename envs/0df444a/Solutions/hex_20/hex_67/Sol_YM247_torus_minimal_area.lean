-- Prove2me | solution 1 for YM247.torus_minimal_area
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:21:21.642667+00:00
-- url     : https://prove2.me/submissions/88e27ad5-74d0-4369-b4af-8343e34afc02

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247
theorem solution (L R T : Nat) (hR : 2 * R ≤ L) (hT : 2 * T ≤ L) :
    2 * (R * T) ≤ L * L := by
  have := Nat.mul_le_mul hR hT
  have e : (2 * R) * (2 * T) = 4 * (R * T) := by grind
  omega
