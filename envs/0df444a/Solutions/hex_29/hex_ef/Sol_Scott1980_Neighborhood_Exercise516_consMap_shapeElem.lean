-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise516.consMap_shapeElem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:22:27.928607+00:00
-- url     : https://prove2.me/submissions/cc86ca00-92f2-4c46-8ab4-8d0110af6aa1

import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Theorems.hex_ef.hex_b5.Thm_Scott1980_Neighborhood_Example44_consMap_strBot
import Theorems.hex_95.hex_6c.Thm_Scott1980_Neighborhood_Example44_consMap_strElem


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
variable {β : Type*}
namespace Scott1980.Neighborhood.Exercise516
theorem _root_.solution (b c : Bool) (σ : Str) :
    (consMap b).toElementMap (shapeElem c σ) = shapeElem c (b :: σ) := by
  cases c with
  | false => rw [shapeElem_false, consMap_strBot]; rfl
  | true => rw [shapeElem_true, consMap_strElem]; rfl
end Scott1980.Neighborhood.Exercise516
