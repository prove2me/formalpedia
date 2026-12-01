-- Prove2me | Definitions.hex_86.hex_02.Def_GreedyUniformity_MixedSpiderTuned
-- name    : GreedyUniformity_MixedSpiderTuned
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T19:06:00.218173+00:00
-- url     : https://prove2.me/theorems/860255e7-a605-55da-bcb6-e4275ba40847
-- title:
--   Mixed Spider Tuned
-- statement:
--   Definitions and structural lemmas for Mixed Spider Tuned, from jfairfaxball-348 (jfairfaxball-348/Greedy-Uniformity-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned Greedy uniformity on finite trees: K1/K2 characterization and mixed-spider bias bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderTuned.lean

module
public import Definitions.hex_7b.hex_97.Def_GreedyUniformity_MixedSpiderFormula
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators
namespace GreedyUniformity
def mixedSpiderTunedL (k : ℕ) : ℕ := 2 ^ k - k
def mixedSpiderA (k : ℕ) : ℚ := (2 ^ k : ℚ) + 1
def mixedSpiderW (k j : ℕ) : ℚ := 2 * (j : ℚ) - (k : ℚ)
noncomputable def binomialAverageQ (k : ℕ) (f : ℕ → ℚ) : ℚ :=
  (1 / (2 ^ k : ℚ)) *
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) * f j
end GreedyUniformity


