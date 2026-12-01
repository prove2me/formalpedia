-- Prove2me | Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
-- name    : GreedyUniformity_FirstInFinset
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T18:53:11.321526+00:00
-- url     : https://prove2.me/theorems/fbd6c229-d6a1-557e-8f7b-e15f2e20d90c
-- title:
--   First In Finset
-- statement:
--   Definitions and structural lemmas for First In Finset, from jfairfaxball-348 (jfairfaxball-348/Greedy-Uniformity-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned Greedy uniformity on finite trees: K1/K2 characterization and mixed-spider bias bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/FirstInFinset.lean

module
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Mathlib.Order.WellFounded
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff


set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
noncomputable def firstInFinset
    (R : Finset V) (hR : R.Nonempty) (order : List V) : V :=
  Function.argminOn (fun x : V => order.idxOf x) (↑R : Set V) (by
    simpa using hR)
noncomputable def firstInFinsetOrders
    (R : Finset V) (hR : R.Nonempty) (a : V) : Finset (List V) := by
  classical
  exact (vertexOrders (V := V)).filter fun order =>
    firstInFinset R hR order = a
end GreedyUniformity


