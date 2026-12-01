-- Prove2me | solution 1 for GreedyUniformity.binomialAverageQ_W_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:15:00.003577+00:00
-- url     : https://prove2.me/submissions/1ae6c13e-e1cc-487c-85fa-1126ff8a3130

module
public import Definitions.hex_a1.hex_aa.Def_GreedyUniformity_MixedSpiderBias
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
public import Theorems.hex_4b.hex_2a.Thm_GreedyUniformity_sum_choose_mul_mixedSpiderW_sq

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution (k : ℕ) :
    binomialAverageQ k (fun j => mixedSpiderW k j ^ 2) = (k : ℚ) := by
  unfold binomialAverageQ
  rw [sum_choose_mul_mixedSpiderW_sq]
  have hN : (2 ^ k : ℚ) ≠ 0 := by positivity
  field_simp [hN]
end GreedyUniformity
