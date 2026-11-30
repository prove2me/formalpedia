-- Prove2me | solution 2 for Scott1980.Neighborhood.Example43.predMap_succMap_natElem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:30:40.397291+00:00
-- url     : https://prove2.me/submissions/d04864ba-9fa8-4d2c-8001-276458e4788d

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Theorems.hex_0e.hex_7e.Thm_Scott1980_Neighborhood_Example43_succMap_natElem
import Theorems.hex_cf.hex_38.Thm_Scott1980_Neighborhood_Example43_predMap_natElem_succ

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example43
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood.Example43
theorem _root_.solution (n : ℕ) :
    predMap.toElementMap (succMap.toElementMap (natElem n)) = natElem n := by
  rw [succMap_natElem, predMap_natElem_succ]
end Scott1980.Neighborhood.Example43
