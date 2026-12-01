-- Prove2me | solution 1 for GreedyUniformity.binomialAverageQ_W_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:06:45.098156+00:00
-- url     : https://prove2.me/submissions/74ba7590-c4fe-4b59-bcfc-f1e8926d360f

module
public import Definitions.hex_7b.hex_97.Def_GreedyUniformity_MixedSpiderFormula
public import Definitions.hex_86.hex_02.Def_GreedyUniformity_MixedSpiderTuned
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_a8.hex_74.Thm_GreedyUniformity_mixedSpider_adj_center_inner
public import Theorems.hex_d5.hex_8e.Thm_GreedyUniformity_mixedSpider_adj_center_leaf
public import Theorems.hex_ef.hex_3f.Thm_GreedyUniformity_mixedSpider_adj_inner_center
public import Theorems.hex_7d.hex_8d.Thm_GreedyUniformity_mixedSpider_adj_inner_outer_iff
public import Theorems.hex_97.hex_c1.Thm_GreedyUniformity_mixedSpider_adj_leaf_center
public import Theorems.hex_62.hex_ba.Thm_GreedyUniformity_mixedSpider_adj_outer_inner_iff
public import Theorems.hex_dc.hex_5a.Thm_GreedyUniformity_mixedSpider_not_adj_center_outer
public import Theorems.hex_b2.hex_7b.Thm_GreedyUniformity_mixedSpider_not_adj_inner_leaf
public import Theorems.hex_a7.hex_84.Thm_GreedyUniformity_mixedSpider_not_adj_outer_leaf
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mixedSpider_adj_center_inner
attribute [local simp] GreedyUniformity.mixedSpider_adj_center_leaf
attribute [local simp] GreedyUniformity.mixedSpider_adj_inner_center
attribute [local simp] GreedyUniformity.mixedSpider_adj_inner_outer_iff
attribute [local simp] GreedyUniformity.mixedSpider_adj_leaf_center
attribute [local simp] GreedyUniformity.mixedSpider_adj_outer_inner_iff
attribute [local simp] GreedyUniformity.mixedSpider_not_adj_center_outer
attribute [local simp] GreedyUniformity.mixedSpider_not_adj_inner_leaf
attribute [local simp] GreedyUniformity.mixedSpider_not_adj_outer_leaf



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution
    {k : ℕ} (hk : 0 < k) :
    binomialAverageQ k (mixedSpiderW k) = 0 := by
  have hchoose :
      (∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ)) =
        (2 ^ k : ℚ) := by
    exact_mod_cast Nat.sum_range_choose k
  have hjchoose :
      (∑ j ∈ Finset.range (k + 1),
          (j : ℚ) * (k.choose j : ℚ)) =
        (k * 2 ^ (k - 1) : ℕ) := by
    exact_mod_cast Nat.sum_range_mul_choose k
  have hpow :
      (2 : ℚ) * (2 ^ (k - 1) : ℚ) = (2 ^ k : ℚ) := by
    cases k with
    | zero => simp at hk
    | succ k =>
        simpa [pow_succ, mul_comm]
  have hsum :
      (∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℚ) * mixedSpiderW k j) = 0 := by
    calc
      (∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℚ) * mixedSpiderW k j) =
          ∑ j ∈ Finset.range (k + 1),
            (2 * ((j : ℚ) * (k.choose j : ℚ)) -
              (k : ℚ) * (k.choose j : ℚ)) := by
              apply Finset.sum_congr rfl
              intro j hj
              simp only [mixedSpiderW]
              ring
      _ =
          2 * (∑ j ∈ Finset.range (k + 1),
            (j : ℚ) * (k.choose j : ℚ)) -
          (k : ℚ) * (∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℚ)) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 0 := by
        rw [hchoose, hjchoose]
        push_cast
        rw [← hpow]
        ring
  simp [binomialAverageQ, hsum]
end GreedyUniformity
