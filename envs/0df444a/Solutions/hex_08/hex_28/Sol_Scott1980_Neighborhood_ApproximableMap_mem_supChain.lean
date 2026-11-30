-- Prove2me | solution 1 for Scott1980.Neighborhood.ApproximableMap.mem_supChain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:48:08.977195+00:00
-- url     : https://prove2.me/submissions/6ed990d9-7d2a-4a95-8c4b-af2ca812b03c

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_32.hex_0a.Def_Scott1980_Neighborhood_Exercise408
import Theorems.hex_ed.hex_74.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_iSupDirected


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap
namespace Scott1980.Neighborhood.ApproximableMap
theorem _root_.solution (s : ℕ → V.Element) (hmono : Monotone s) {Z : Set α} :
    (supChain s hmono).mem Z ↔ ∃ n, (s n).mem Z :=
  NeighborhoodSystem.mem_iSupDirected s _
end Scott1980.Neighborhood.ApproximableMap
