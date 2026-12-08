-- Prove2me | solution 3 for Scott1980.Neighborhood.Exercise114.ns_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:30:58.044372+00:00
-- url     : https://prove2.me/submissions/839aa790-c6c2-47d2-a156-145251e21174

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic
import Definitions.hex_8b.hex_09.Def_Scott1980_Neighborhood_Exercise114
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise114
open Scott1980.Neighborhood NeighborhoodSystem
theorem solution {X : Set ℕ} : neighborhoodSystem.mem X ↔ mem X := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold neighborhoodSystem.mem; try unfold mem; first | tauto | simp_all | grind | aesop)
