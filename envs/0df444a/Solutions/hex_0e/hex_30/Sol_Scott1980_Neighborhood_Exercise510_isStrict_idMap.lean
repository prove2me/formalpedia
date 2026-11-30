-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise510.isStrict_idMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:44:10.134125+00:00
-- url     : https://prove2.me/submissions/11655509-b1fe-49c8-8f78-1c90a64a9169

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
namespace Scott1980.Neighborhood.Exercise510
theorem _root_.solution : IsStrict (idMap V₀) := by
  rintro Y ⟨_, hY, hsub⟩
  exact Set.Subset.antisymm (V₀.sub_master hY) hsub
end Scott1980.Neighborhood.Exercise510
