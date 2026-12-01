-- Prove2me | Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
-- name    : GreedyUniformity_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T18:45:12.789301+00:00
-- url     : https://prove2.me/theorems/9d7a4e3b-f523-5c81-bbc8-265e19141802
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from jfairfaxball-348 (jfairfaxball-348/Greedy-Uniformity-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned Greedy uniformity on finite trees: K1/K2 characterization and mixed-spider bias bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
section Greedy
variable (G : SimpleGraph V) [DecidableRel G.Adj]
end Greedy
end GreedyUniformity


