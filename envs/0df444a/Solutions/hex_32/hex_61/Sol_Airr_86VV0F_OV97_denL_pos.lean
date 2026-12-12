-- Prove2me | solution 1 for Airr_86VV0F.OV97.denL_pos
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:36:19.552206+00:00
-- url     : https://prove2.me/submissions/08262027-380a-49ca-994a-877e38a70ac5

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n m : Int) (hn : 3 ≤ n) (hm : 0 ≤ m) : 0 < denL n m := by
  unfold denL
  exact Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by omega) (by omega)) hm
