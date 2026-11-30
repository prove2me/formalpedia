-- Prove2me | solution 1 for Scott1980.Neighborhood.subU_principal_eq_of_rel_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:20:51.384159+00:00
-- url     : https://prove2.me/submissions/20748b29-c4dd-40a1-ace5-e7095a31ee90

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
import Theorems.hex_6e.hex_7d.Thm_Scott1980_Neighborhood_ApproximableMap_rel_iff_mem_principal
import Theorems.hex_2a.hex_52.Thm_Scott1980_Neighborhood_principal_le_of_mem
import Theorems.hex_1c.hex_ef.Thm_Scott1980_Neighborhood_toElementMap_le_self_of_le_idMap


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution {T : Set ℚ} (hT : U.mem T) (hTT : subU.rel T T) :
    subU.toElementMap (U.principal hT) = U.principal hT := by
  apply le_antisymm
  · exact toElementMap_le_self_of_le_idMap isProjection_subU.2 _
  · exact principal_le_of_mem ((subU.rel_iff_mem_principal hT).mp hTT)
end Scott1980.Neighborhood
