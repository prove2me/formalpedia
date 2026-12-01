-- Prove2me | Definitions.hex_08.hex_0c.Def_GreedyUniformity_Marginal
-- name    : GreedyUniformity_Marginal
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T18:54:15.109028+00:00
-- url     : https://prove2.me/theorems/080c821f-3c61-5b72-bd71-7ccccff72293
-- title:
--   Marginal
-- statement:
--   Definitions and structural lemmas for Marginal, from jfairfaxball-348 (jfairfaxball-348/Greedy-Uniformity-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned Greedy uniformity on finite trees: K1/K2 characterization and mixed-spider bias bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Marginal.lean

module
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
noncomputable def ordersSelecting (G : SimpleGraph V) (y : V) :
    Finset (List V) := by
  classical
  exact (vertexOrders (V := V)).filter fun l => y ∈ greedyOutput G l
end GreedyUniformity


