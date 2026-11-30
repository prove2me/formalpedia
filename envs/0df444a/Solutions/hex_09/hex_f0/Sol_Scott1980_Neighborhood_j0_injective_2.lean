-- Prove2me | solution 2 for Scott1980.Neighborhood.j0_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:57:17.425422+00:00
-- url     : https://prove2.me/submissions/98c2bf3e-7e65-42f6-96ba-4b0248d12c6d

import Definitions.hex_ea.hex_3f.Def_Scott1980_Neighborhood_Example62
import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_e4.hex_36.Def_Scott1980_Neighborhood_Example62C
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ExampleB Example44 Example62
variable {α β γ : Type*}
namespace Scott1980.Neighborhood
theorem _root_.solution {X X' : Set α}
    (h : (j0 X : Set (Option (α ⊕ β ⊕ γ))) = j0 X') : X = X' :=
  Set.Subset.antisymm (j0_subset_j0.mp h.subset) (j0_subset_j0.mp h.symm.subset)
end Scott1980.Neighborhood
