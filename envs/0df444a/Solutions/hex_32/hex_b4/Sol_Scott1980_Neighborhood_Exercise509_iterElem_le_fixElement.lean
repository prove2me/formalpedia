-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise509.iterElem_le_fixElement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:25:20.246345+00:00
-- url     : https://prove2.me/submissions/da3092fc-2b77-42c8-ae5e-276d3ffb0542

import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
import Definitions.hex_72.hex_5a.Def_Scott1980_Neighborhood_Exercise509
import Theorems.hex_8d.hex_d8.Thm_Scott1980_Neighborhood_ApproximableMap_fixElement_eq_iSupDirected
import Theorems.hex_73.hex_78.Thm_Scott1980_Neighborhood_NeighborhoodSystem_le_iSupDirected


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap
namespace Scott1980.Neighborhood.ApproximableMap
theorem _root_.solution (f : ApproximableMap V V) (n : ℕ) :
    f.iterElem n ≤ f.fixElement := by
  rw [fixElement_eq_iSupDirected f]
  exact NeighborhoodSystem.le_iSupDirected f.iterElem _ n
end Scott1980.Neighborhood.ApproximableMap
