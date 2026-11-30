-- Prove2me | solution 1 for Scott1980.Neighborhood.Example12.neighborhoodSystem.not_elemZero_le_elemOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:40:15.758147+00:00
-- url     : https://prove2.me/submissions/586cc4bd-5336-4a46-ac8a-ed7582cf987b

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal


section
set_option autoImplicit true
namespace Scott1980.Neighborhood.Example12
private theorem zero_ne_master : zero ≠ master := by
  intro h
  have : (1 : Token) ∈ zero := h ▸ (by simp [master])
  simp [zero] at this
namespace neighborhoodSystem
open NeighborhoodSystem
private theorem zero_ne_one : zero ≠ (one : Set Token) := by
  intro h
  have h0 : (0 : Token) ∈ zero := by simp [zero]
  rw [h] at h0
  simp [one] at h0
end neighborhoodSystem
end Scott1980.Neighborhood.Example12
end

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example12
open Scott1980.Neighborhood.Example12.neighborhoodSystem
open NeighborhoodSystem
namespace Scott1980.Neighborhood.Example12.neighborhoodSystem
theorem _root_.solution : ¬ elemZero ≤ elemOne := by
  intro h
  rcases h zero (Or.inr rfl) with h' | h'
  · exact zero_ne_master h'
  · exact zero_ne_one h'
end Scott1980.Neighborhood.Example12.neighborhoodSystem
