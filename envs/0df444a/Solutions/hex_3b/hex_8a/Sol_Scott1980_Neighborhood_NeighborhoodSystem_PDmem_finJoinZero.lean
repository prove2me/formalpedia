-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.PDmem_finJoinZero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:42:17.53516+00:00
-- url     : https://prove2.me/submissions/1d6a7b11-d9d8-44f7-8784-82f1ad28b940

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Mathlib.Tactic
import Definitions.hex_c2.hex_16.Def_Scott1980_Neighborhood_Definition711

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution {W : Set (Set α)} :
    (V.PDfinJoinZero).mem W ↔ W = V.PowerDomain.master := by
  rw [PDfinJoinZero, mem_bot, PowerDomain_master]
end Scott1980.Neighborhood.NeighborhoodSystem
