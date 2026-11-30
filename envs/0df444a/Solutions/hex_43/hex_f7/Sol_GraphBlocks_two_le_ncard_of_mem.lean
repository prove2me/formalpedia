-- Prove2me | solution 1 for GraphBlocks.two_le_ncard_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:56:55.633626+00:00
-- url     : https://prove2.me/submissions/eded8f56-170a-4e4a-b529-e816356adec4

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_7c.hex_11.Thm_BrooksTheorem_Aux_mem_nb
public import Theorems.hex_6b.hex_f3.Thm_BrooksTheorem_Aux_restr_adj
attribute [local simp] BrooksTheorem.Aux.mem_nb
attribute [local simp] BrooksTheorem.Aux.restr_adj



set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}
namespace GraphBlocks
theorem _root_.solution [Finite V] {S : Set V} {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) : 2 ≤ S.ncard := by
  have hsub : ({x, y} : Set V) ⊆ S := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> assumption
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rwa [Set.ncard_pair hxy] at this
end GraphBlocks
