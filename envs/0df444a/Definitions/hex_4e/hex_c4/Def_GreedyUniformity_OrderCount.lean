-- Prove2me | Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
-- name    : GreedyUniformity_OrderCount
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T18:52:08.146252+00:00
-- url     : https://prove2.me/theorems/4ec46e38-d479-5435-a88b-27b9af32d5f9
-- title:
--   Order Count
-- statement:
--   Definitions and structural lemmas for Order Count, from jfairfaxball-348 (jfairfaxball-348/Greedy-Uniformity-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned Greedy uniformity on finite trees: K1/K2 characterization and mixed-spider bias bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OrderCount.lean

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
noncomputable def firstOfThreeOrders (a b c : V) : Finset (List V) := by
  classical
  exact (vertexOrders (V := V)).filter fun l =>
    l.idxOf a < l.idxOf b ∧ l.idxOf a < l.idxOf c
end GreedyUniformity


