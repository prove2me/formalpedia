-- Prove2me | Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
-- name    : GreedyUniformity_MixedSpiderMoments
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T19:12:51.825528+00:00
-- url     : https://prove2.me/theorems/41a579c1-9fdb-5a11-9835-52e9b0c7e2f2
-- title:
--   Mixed Spider Moments
-- statement:
--   Definitions and structural lemmas for Mixed Spider Moments, from jfairfaxball-348 (jfairfaxball-348/Greedy-Uniformity-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned Greedy uniformity on finite trees: K1/K2 characterization and mixed-spider bias bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMoments.lean

module
public import Definitions.hex_a1.hex_aa.Def_GreedyUniformity_MixedSpiderBias
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators
namespace GreedyUniformity
def mixedSpiderWReal (k j : ℕ) : ℝ :=
  2 * (j : ℝ) - (k : ℝ)
noncomputable def mixedSpiderAbsMomentSum (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (k.choose j : ℝ) * |mixedSpiderWReal k j|
end GreedyUniformity


