-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise414.gfpSet_isFixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:31:47.606688+00:00
-- url     : https://prove2.me/submissions/3a0f1e1a-d526-4388-baec-f77c924a2ab8

import Mathlib.Data.Set.Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Theorems.hex_21.hex_e1.Thm_Scott1980_Neighborhood_Exercise414_subset_gfpSet
import Theorems.hex_51.hex_a3.Thm_Scott1980_Neighborhood_Exercise414_gfpSet_subset_f

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise414
variable {A : Type*}
namespace Scott1980.Neighborhood.Exercise414
theorem _root_.solution (f : Set A → Set A) (hf : Monotone f) :
    f (gfpSet f) = gfpSet f := by
  have hsub : gfpSet f ⊆ f (gfpSet f) := gfpSet_subset_f f hf
  have hsup : f (gfpSet f) ⊆ gfpSet f := subset_gfpSet f (hf hsub)
  exact Set.Subset.antisymm hsup hsub
end Scott1980.Neighborhood.Exercise414
