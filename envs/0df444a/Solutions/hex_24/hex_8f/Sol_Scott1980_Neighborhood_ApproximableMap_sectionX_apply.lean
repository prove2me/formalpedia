-- Prove2me | solution 1 for Scott1980.Neighborhood.ApproximableMap.sectionX_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:21:44.000168+00:00
-- url     : https://prove2.me/submissions/40508a5a-41ac-4ac4-b5d1-bc5632681909

import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_0e.hex_ef.Def_Scott1980_Neighborhood_Proposition53
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp
import Theorems.hex_49.hex_30.Thm_Scott1980_Neighborhood_swapC_apply
import Theorems.hex_e3.hex_ca.Thm_Scott1980_Neighborhood_toElementMap_curry_apply
attribute [local simp] Scott1980.Neighborhood.swapC_apply



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
open Scott1980.Neighborhood.ApproximableMap
namespace Scott1980.Neighborhood.ApproximableMap
theorem _root_.solution (τ : ApproximableMap (prod V₀ V₁) V₀) (y : V₁.Element) (x : V₀.Element) :
    (sectionX τ y).toElementMap x = τ.toElementMap (pair x y) := by
  rw [sectionX, toElementMap_curry_apply, toElementMap_comp, swapC_apply]
end Scott1980.Neighborhood.ApproximableMap
