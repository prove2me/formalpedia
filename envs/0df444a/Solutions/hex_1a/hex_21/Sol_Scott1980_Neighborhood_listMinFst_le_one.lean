-- Prove2me | solution 1 for Scott1980.Neighborhood.listMinFst_le_one
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:10:03.144398+00:00
-- url     : https://prove2.me/submissions/120802b0-f003-4651-95c4-705893a42a16

import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
import Definitions.hex_de.hex_d3.Def_Scott1980_Neighborhood_Exercise812e
import Definitions.hex_b6.hex_d1.Def_Scott1980_Neighborhood_UBisection2
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem solution (L : List (ℚ × ℚ)) : listMinFst L ≤ 1 := by
  exact foldl_minFst_le_seed L 1
