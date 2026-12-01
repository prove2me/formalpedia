-- Prove2me | Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
-- name    : GreedyUniformity_Bridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T18:49:38.492863+00:00
-- url     : https://prove2.me/theorems/442dfce3-f351-5606-a16c-f4fe71b18770
-- title:
--   Bridge
-- statement:
--   Definitions and structural lemmas for Bridge, from jfairfaxball-348 (jfairfaxball-348/Greedy-Uniformity-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned Greedy uniformity on finite trees: K1/K2 characterization and mixed-spider bias bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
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


