-- Prove2me | solution 2 for Scott1980.Neighborhood.listMinFst_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:03:57.656431+00:00
-- url     : https://prove2.me/submissions/4fc54540-54c7-49f9-b0b6-5b9723f5d817

import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
import Definitions.hex_de.hex_d3.Def_Scott1980_Neighborhood_Exercise812e
import Definitions.hex_b6.hex_d1.Def_Scott1980_Neighborhood_UBisection2

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution (L : List (ℚ × ℚ)) : listMinFst L ≤ 1 := foldl_minFst_le_seed L 1
end Scott1980.Neighborhood
