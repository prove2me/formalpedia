-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise516.negMap_negMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:41:25.247148+00:00
-- url     : https://prove2.me/submissions/c7b769bd-2f6b-4480-a6ec-aba03d3ffb14

import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Theorems.hex_90.hex_8e.Thm_Scott1980_Neighborhood_Exercise516_negMap_comp_negMap
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
variable {β : Type*}
namespace Scott1980.Neighborhood.Exercise516
theorem _root_.solution (x : C.Element) : negMap.toElementMap (negMap.toElementMap x) = x := by
  have h := negMap_comp_negMap
  rw [← toElementMap_comp, h, toElementMap_idMap]
end Scott1980.Neighborhood.Exercise516
