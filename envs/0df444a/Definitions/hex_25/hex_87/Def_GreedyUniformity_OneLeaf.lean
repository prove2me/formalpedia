-- Prove2me | Definitions.hex_25.hex_87.Def_GreedyUniformity_OneLeaf
-- name    : GreedyUniformity_OneLeaf
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T18:57:55.806308+00:00
-- url     : https://prove2.me/theorems/2587086d-6d66-55ee-b4cb-0258e8357571
-- title:
--   One Leaf
-- statement:
--   Definitions and structural lemmas for One Leaf, from jfairfaxball-348 (jfairfaxball-348/Greedy-Uniformity-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned Greedy uniformity on finite trees: K1/K2 characterization and mixed-spider bias bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OneLeaf.lean

module
public import Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
section OneLeaf
variable (G : SimpleGraph V) [DecidableRel G.Adj]
end OneLeaf
end GreedyUniformity


