-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise123.filters_sequence_determined
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:24:11.809746+00:00
-- url     : https://prove2.me/submissions/5db031f0-3407-484d-aa39-3b9dcf47e888

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_8d.hex_59.Def_Scott1980_Neighborhood_Exercise123
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise123
open NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α) (enum : ℕ → Set α) [DecidablePred V.mem]
variable (henum : ∀ n, V.mem (enum n))
include henum
variable (hsurj : ∀ {X : Set α}, V.mem X → ∃ n, enum n = X)
include hsurj
omit [DecidablePred V.mem]
namespace Scott1980.Neighborhood.Exercise123
theorem _root_.solution (x : V.Element) :
    ∃ s : ℕ → Set α, (∀ n, V.mem (s n)) ∧ ∀ Z, x.mem Z ↔ (V.mem Z ∧ ∃ n, s n ⊆ Z) := by
  classical
  refine ⟨fun i => if x.mem (enum i) then enum i else V.master, ?_, ?_⟩
  · intro n
    by_cases h : x.mem (enum n)
    · simp only [if_pos h]; exact henum n
    · simp only [if_neg h]; exact V.master_mem
  · intro Z
    constructor
    · intro hZ
      obtain ⟨k, hk⟩ := hsurj (x.sub hZ)
      have hxk : x.mem (enum k) := by rw [hk]; exact hZ
      refine ⟨x.sub hZ, k, ?_⟩
      show (if x.mem (enum k) then enum k else V.master) ⊆ Z
      rw [if_pos hxk]; exact hk.subset
    · rintro ⟨hZmem, n, hn⟩
      have hsx : x.mem (if x.mem (enum n) then enum n else V.master) := by
        by_cases h : x.mem (enum n)
        · simp only [if_pos h]; exact h
        · simp only [if_neg h]; exact x.master_mem
      exact x.up_mem hsx hZmem hn
end Scott1980.Neighborhood.Exercise123
