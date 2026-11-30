-- Prove2me | solution 1 for GraphBlocks.isNonseparable_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:56:57.396822+00:00
-- url     : https://prove2.me/submissions/89e7b5ed-151c-4d7f-96b9-842543892fe8

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_30.hex_d8.Thm_GraphBlocks_sconn_singleton
public import Theorems.hex_92.hex_ac.Thm_GraphBlocks_isNonseparable_iff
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
theorem _root_.solution (a : V) : IsNonseparable G {a} := by
  rw [isNonseparable_iff]
  refine ⟨sconn_singleton a, fun x _ h => ?_⟩
  simp at h
end GraphBlocks
