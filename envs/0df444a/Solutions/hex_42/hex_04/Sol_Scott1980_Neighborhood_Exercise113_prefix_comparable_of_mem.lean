-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise113.prefix_comparable_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:49:54.682946+00:00
-- url     : https://prove2.me/submissions/22e64dec-8b44-46b1-b790-f74b57197246

import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_79.hex_e7.Def_Scott1980_Neighborhood_Theorem111
import Mathlib.Tactic
import Definitions.hex_49.hex_84.Def_Scott1980_Neighborhood_Exercise113
import Theorems.hex_10.hex_41.Thm_Scott1980_Neighborhood_Exercise113_prefixSeq_length
import Theorems.hex_6f.hex_71.Thm_Scott1980_Neighborhood_ExampleB_prepend_nil
import Theorems.hex_78.hex_b4.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_iInter
import Theorems.hex_08.hex_a6.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_iUnion
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.ExampleB.prepend_nil
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_iInter
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_iUnion
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal


attribute [local simp] Scott1980.Neighborhood.Exercise113.prefixSeq_length

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise113
open Scott1980.Neighborhood NeighborhoodSystem ExampleB
namespace Scott1980.Neighborhood.Exercise113
theorem _root_.solution {σ τ : Str} (y : B.Element)
    (hσ : y.mem (cone σ)) (hτ : y.mem (cone τ)) : σ <+: τ ∨ τ <+: σ := by
  have hi : y.mem (cone σ ∩ cone τ) := y.inter_mem hσ hτ
  obtain ⟨ρ, hρ⟩ := y.sub hi
  rcases cone_trichotomy σ τ with h | h | h
  · exact Or.inr (cone_subset_cone.mp h)
  · exact Or.inl (cone_subset_cone.mp h)
  · exfalso
    have hmem : ρ ∈ cone ρ := mem_cone.mpr List.prefix_rfl
    rw [← hρ, h] at hmem
    simp at hmem
end Scott1980.Neighborhood.Exercise113
