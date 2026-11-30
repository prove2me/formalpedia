-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise419.oneMap_strElem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:58:21.782439+00:00
-- url     : https://prove2.me/submissions/6f83b7ac-27e6-4a3d-87d6-77a89a9faa92

import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
import Theorems.hex_b5.hex_06.Thm_Scott1980_Neighborhood_Exercise419_liftC_strElem

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise419
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44
variable {β : Type*}
local notation "𝕥" => Example23.trueElt
local notation "𝕗" => Example23.falseElt
namespace Scott1980.Neighborhood.Exercise419
theorem _root_.solution (σ : Str) :
    oneMap.toElementMap (strElem σ) = headValC T 𝕗 𝕗 𝕥 σ :=
  liftC_strElem T (headValC T T.bot 𝕗 𝕥) (headValC T 𝕗 𝕗 𝕥)
    (headValC_bot_le T T.bot 𝕗 𝕥) (headValC_bot_le T 𝕗 𝕗 𝕥) σ
end Scott1980.Neighborhood.Exercise419
