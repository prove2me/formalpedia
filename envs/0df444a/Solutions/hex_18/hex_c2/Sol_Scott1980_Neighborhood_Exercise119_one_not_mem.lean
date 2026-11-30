-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise119.one_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:59:14.259649+00:00
-- url     : https://prove2.me/submissions/d3eadf72-36dd-415d-b622-d7bfda0d9f0e

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_2a.hex_6e.Def_Scott1980_Neighborhood_Exercise119
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal



set_option autoImplicit true
set_option linter.unusedSimpArgs false
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise119
open Scott1980.Neighborhood
namespace Scott1980.Neighborhood.Exercise119
theorem _root_.solution : ¬ mem ({1} : Set Tok) := by
  intro h
  rcases (mem_iff _).mp h with h | h | h
  · have h0 : (0 : Tok) ∈ master := by simp [master]
    rw [← h] at h0; simp at h0
  · have h0 : (0 : Tok) ∈ a := by simp [a]
    rw [← h] at h0; simp at h0
  · have h2 : (2 : Tok) ∈ b := by simp [b]
    rw [← h] at h2; simp at h2
end Scott1980.Neighborhood.Exercise119
