-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise811.isProjection_a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:12:31.148065+00:00
-- url     : https://prove2.me/submissions/2b1d36e6-00a4-4ce1-980c-6b2fb4c7d30d

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Definitions.hex_bf.hex_8b.Def_Scott1980_Neighborhood_Exercise811
import Theorems.hex_6f.hex_73.Thm_Scott1980_Neighborhood_Exercise811_aRel_le
import Theorems.hex_e5.hex_8d.Thm_Scott1980_Neighborhood_Exercise811_isRetraction_a

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise811
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood.Exercise811
theorem _root_.solution : IsProjection a := by
  refine ⟨isRetraction_a, ?_⟩
  rintro X Y ⟨r, s, hr0, hr1, hs0, hs1, rfl, rfl, hcond⟩
  exact ⟨⟨r, hr0, hr1, rfl⟩, ⟨s, hs0, hs1, rfl⟩, Set.Ico_subset_Ico le_rfl (aRel_le hcond)⟩
end Scott1980.Neighborhood.Exercise811
