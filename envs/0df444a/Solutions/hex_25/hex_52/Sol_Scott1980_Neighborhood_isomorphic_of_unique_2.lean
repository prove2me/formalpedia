-- Prove2me | solution 2 for Scott1980.Neighborhood.isomorphic_of_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:45:17.402636+00:00
-- url     : https://prove2.me/submissions/8bb201e1-853b-410e-85e4-9d13d34d5b5b

import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_db.hex_27.Def_Scott1980_Neighborhood_Exercise825Unit

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*}
namespace Scott1980.Neighborhood
theorem _root_.solution (V₀ : NeighborhoodSystem α) (V₁ : NeighborhoodSystem β)
    [Unique V₀.Element] [Unique V₁.Element] : V₀ ≅ᴰ V₁ :=
  ⟨isoOfUnique V₀ V₁⟩
end Scott1980.Neighborhood
