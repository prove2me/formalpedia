-- Prove2me | solution 1 for Scott1980.Neighborhood.Example23.parityMap_rel_cone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:01:56.972529+00:00
-- url     : https://prove2.me/submissions/f7908348-507b-4fd5-8023-39d55cd1a1ff

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Theorems.hex_e2.hex_d9.Thm_Scott1980_Neighborhood_ExampleB_cone_injective


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example23
open Scott1980.Neighborhood NeighborhoodSystem ExampleB
namespace Scott1980.Neighborhood.Example23
theorem _root_.solution (σ : Str) (Y : Set Example12.Token) :
    parityMap.rel (cone σ) Y ↔ (valElt (scan σ)).mem Y := by
  constructor
  · rintro ⟨ρ, hρ, hval⟩
    rw [cone_injective hρ]
    exact hval
  · intro hval
    exact ⟨σ, rfl, hval⟩
end Scott1980.Neighborhood.Example23
