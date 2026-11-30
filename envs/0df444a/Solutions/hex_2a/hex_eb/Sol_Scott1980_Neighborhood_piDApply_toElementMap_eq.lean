-- Prove2me | solution 1 for Scott1980.Neighborhood.piDApply_toElementMap_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:18:17.477131+00:00
-- url     : https://prove2.me/submissions/7823a559-bdfd-4032-98d2-a85bf8b99f73

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
import Theorems.hex_85.hex_f7.Thm_Scott1980_Neighborhood_toElementMap_piDApply
import Theorems.hex_63.hex_ab.Thm_Scott1980_Neighborhood_toElementMap_idem_of_isRetraction


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution (d f : ApproximableMap U U) (t : U.Element) :
    (piDApply d f).toElementMap (subU.toElementMap t) =
      (toApproxMap (jArrow.toElementMap (subU.toElementMap (d.toElementMap
          (subU.toElementMap t))))).toElementMap (f.toElementMap (subU.toElementMap t)) := by
  rw [toElementMap_piDApply, toElementMap_idem_of_isRetraction isProjection_subU.1 t]
end Scott1980.Neighborhood
