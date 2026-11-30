-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise115.stem_three_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:07:12.686562+00:00
-- url     : https://prove2.me/submissions/8e88c597-ca68-4d87-9860-4e403cbda969

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_f4.hex_2c.Def_Scott1980_Neighborhood_Exercise115
import Theorems.hex_70.hex_98.Thm_Scott1980_Neighborhood_Exercise115_stem_mem
import Theorems.hex_97.hex_4c.Thm_Scott1980_Neighborhood_Exercise115_stem_mem_univ
import Theorems.hex_59.hex_2f.Thm_Scott1980_Neighborhood_Exercise115_stem_mem_pair
import Theorems.hex_94.hex_83.Thm_Scott1980_Neighborhood_Exercise115_stem_mem_zero
import Theorems.hex_0c.hex_d9.Thm_Scott1980_Neighborhood_Exercise115_stem_principal_lt
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal


attribute [local simp] Scott1980.Neighborhood.Exercise115.stem_mem

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise115
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise115
theorem _root_.solution : ∃ a b c : stem.Element, a < b ∧ b < c := by
  refine ⟨stem.principal stem_mem_univ, stem.principal stem_mem_pair,
    stem.principal stem_mem_zero, ?_, ?_⟩
  · refine stem_principal_lt stem_mem_univ stem_mem_pair (Set.subset_univ _) ?_
    intro h
    have : (2 : ℕ) ∈ ({0, 1} : Set ℕ) := h ▸ Set.mem_univ 2
    simp at this
  · refine stem_principal_lt stem_mem_pair stem_mem_zero
      (Set.singleton_subset_iff.mpr (by simp)) ?_
    intro h
    have : (1 : ℕ) ∈ ({0} : Set ℕ) := h ▸ (by simp : (1 : ℕ) ∈ ({0, 1} : Set ℕ))
    simp at this
end Scott1980.Neighborhood.Exercise115
