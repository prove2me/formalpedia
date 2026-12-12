-- Prove2me | solution 2 for Airr_86VV0F.OV97.denL_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:45:10.953655+00:00
-- url     : https://prove2.me/submissions/e8b3cc60-f94d-4584-bb03-44ceac2c5d7a

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n m : Int) (hn : 3 ≤ n) (hm : 0 ≤ m) : 0 < denL n m := by
  unfold denL
  have h1 : 0 < (n + m) * (n + m - 2) := Int.mul_pos (by omega) (by omega)
  omega
