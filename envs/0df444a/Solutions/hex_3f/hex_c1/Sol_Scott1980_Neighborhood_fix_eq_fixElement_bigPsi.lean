-- Prove2me | solution 1 for Scott1980.Neighborhood.fix_eq_fixElement_bigPsi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:30:58.002277+00:00
-- url     : https://prove2.me/submissions/0522feb3-cd3b-434d-8c66-f6f28391167c

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_4c.hex_fa.Def_Scott1980_Neighborhood_Exercise409
import Theorems.hex_b6.hex_b1.Thm_Scott1980_Neighborhood_bigPsi_fix
import Theorems.hex_65.hex_1d.Thm_Scott1980_Neighborhood_bigPsi_least
import Theorems.hex_b4.hex_b0.Thm_Scott1980_Neighborhood_ApproximableMap_fixElement_le_of_toElementMap_le
import Theorems.hex_6e.hex_51.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_fixElement


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*}
namespace Scott1980.Neighborhood
theorem _root_.solution (V : NeighborhoodSystem α) :
    toFilter (fixMap V) = (bigPsi V).fixElement := by
  apply le_antisymm
  · exact bigPsi_least V _ (le_of_eq (toElementMap_fixElement (bigPsi V)))
  · exact fixElement_le_of_toElementMap_le (bigPsi V) (le_of_eq (bigPsi_fix V))
end Scott1980.Neighborhood
