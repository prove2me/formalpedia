-- Prove2me | Definitions.hex_7b.hex_97.Def_GreedyUniformity_MixedSpiderFormula
-- name    : GreedyUniformity_MixedSpiderFormula
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T19:05:30.739506+00:00
-- url     : https://prove2.me/theorems/7b97c6bf-6fc4-5f15-b4f8-a9b7229feecf
-- title:
--   Mixed Spider Formula
-- statement:
--   Definitions and structural lemmas for Mixed Spider Formula, from jfairfaxball-348 (jfairfaxball-348/Greedy-Uniformity-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned Greedy uniformity on finite trees: K1/K2 characterization and mixed-spider bias bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFormula.lean

module
public import Definitions.hex_dd.hex_bd.Def_GreedyUniformity_MixedSpiderMIS
public import Mathlib.Data.Nat.Choose.Sum
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators
namespace GreedyUniformity
def mixedSpiderN (k : ℕ) : ℕ := 2 ^ k
def mixedSpiderDenom (l j : ℕ) : ℕ := l + 2 * j + 1
noncomputable def mixedSpiderCenterFormula (k l : ℕ) : ℚ :=
  (1 / (mixedSpiderN k : ℚ)) *
    ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℚ) / (mixedSpiderDenom l j : ℚ)
noncomputable def mixedSpiderNoncenterFormula (k l j : ℕ) : ℚ :=
  (1 / (mixedSpiderN k : ℚ)) *
    (1 - 1 / (mixedSpiderDenom l j : ℚ))
end GreedyUniformity


