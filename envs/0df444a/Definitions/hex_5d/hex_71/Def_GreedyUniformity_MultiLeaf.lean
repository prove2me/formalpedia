-- Prove2me | Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
-- name    : GreedyUniformity_MultiLeaf
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T18:55:46.973144+00:00
-- url     : https://prove2.me/theorems/5d7139a8-37f0-5a4f-bdf8-b2d4fe10e7eb
-- title:
--   Multi Leaf
-- statement:
--   Definitions and structural lemmas for Multi Leaf, from jfairfaxball-348 (jfairfaxball-348/Greedy-Uniformity-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned Greedy uniformity on finite trees: K1/K2 characterization and mixed-spider bias bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MultiLeaf.lean

module
public import Definitions.hex_08.hex_0c.Def_GreedyUniformity_Marginal
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
section MultiLeaf
variable (G : SimpleGraph V) [DecidableRel G.Adj]
end MultiLeaf
end GreedyUniformity


