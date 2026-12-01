-- Prove2me | Definitions.hex_bb.hex_65.Def_GreedyUniformity_MixedSpiderOrderAsymptotic
-- name    : GreedyUniformity_MixedSpiderOrderAsymptotic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T19:40:25.851262+00:00
-- url     : https://prove2.me/theorems/bb655587-9b93-557c-aac5-928ccdbb706b
-- title:
--   Mixed Spider Order Asymptotic
-- statement:
--   Definitions and structural lemmas for Mixed Spider Order Asymptotic, from jfairfaxball-348 (jfairfaxball-348/Greedy-Uniformity-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned Greedy uniformity on finite trees: K1/K2 characterization and mixed-spider bias bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderAsymptotic.lean

module
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace GreedyUniformity
def mixedSpiderTunedOrder (k : ℕ) : ℕ :=
  2 ^ k + k + 1
end GreedyUniformity


