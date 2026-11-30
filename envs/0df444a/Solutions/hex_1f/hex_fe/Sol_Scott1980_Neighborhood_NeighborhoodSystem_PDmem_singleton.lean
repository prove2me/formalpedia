-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.PDmem_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:43:15.304715+00:00
-- url     : https://prove2.me/submissions/221c6f05-6164-4c1c-8ee2-8e9c0625c951

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Mathlib.Tactic
import Definitions.hex_c2.hex_16.Def_Scott1980_Neighborhood_Definition711
import Theorems.hex_b4.hex_c8.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDmem_finJoinSucc

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution {x : V.Element} {W : Set (Set α)} :
    (V.PDsingleton x).mem W ↔
      ∃ X, x.mem X ∧ V.PowerDomain.mem W ∧ V.upSet X ⊆ W := by
  rw [PDsingleton, PDfinJoin, PDmem_finJoinSucc, PDmemFinJoin]
  constructor
  · rintro ⟨X, hX, hPD, hsub⟩
    exact ⟨X 0, hX 0, hPD, hsub 0⟩
  · rintro ⟨X, hX, hPD, hsub⟩
    refine ⟨fun _ => X, fun _ => hX, hPD, fun _ => hsub⟩
end Scott1980.Neighborhood.NeighborhoodSystem
