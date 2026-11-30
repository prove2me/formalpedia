-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise123.greedyElement_mem_acc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:31:38.371129+00:00
-- url     : https://prove2.me/submissions/2f959a3f-1c21-43f3-9562-1a57661671ea

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_8d.hex_59.Def_Scott1980_Neighborhood_Exercise123

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise123
open NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α) (enum : ℕ → Set α) [DecidablePred V.mem]
variable (henum : ∀ n, V.mem (enum n))
include henum
namespace Scott1980.Neighborhood.Exercise123
theorem _root_.solution (n : ℕ) : (greedyElement V enum henum).mem (acc V enum n) := by
  refine ⟨acc_mem V enum henum n, n + 1, ?_⟩
  rw [acc_eq_interUpTo V enum]
end Scott1980.Neighborhood.Exercise123
