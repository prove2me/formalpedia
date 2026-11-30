-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise823.tOp_fixOp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:25:55.902629+00:00
-- url     : https://prove2.me/submissions/32172848-b9a0-446d-9d95-3d358e0f6986

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_51.hex_9e.Def_Scott1980_Neighborhood_Exercise816
import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Theorems.hex_6e.hex_51.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_fixElement


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6
open Scott1980.Neighborhood.Exercise823
variable {α : Type} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood.Exercise823
theorem _root_.solution (t : ApproximableMap (funSpace E E) (funSpace E E)) :
    tOp t (fixOp t) = fixOp t := by
  show toApproxMap (t.toElementMap (toFilter (toApproxMap t.fixElement))) = toApproxMap t.fixElement
  rw [toFilter_toApproxMap, toElementMap_fixElement]
end Scott1980.Neighborhood.Exercise823
