-- Prove2me | solution 3 for Scott1980.Neighborhood.NeighborhoodSystem.mem_preFix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:11.471588+00:00
-- url     : https://prove2.me/submissions/cd53b678-640b-4a0e-a0ba-d1eaabbb7631

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem
theorem solution {f : V.Element → V.Element} {x : V.Element} :
    x ∈ preFix f ↔ f x ≤ x := by 
  exact Iff.rfl
