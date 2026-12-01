-- Prove2me | solution 1 for GreedyUniformity.mixedSpider_absMoment_average_le_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:15:09.700942+00:00
-- url     : https://prove2.me/submissions/c0e54a50-605e-4ed5-a5c5-9f23c8179927

module
public import Definitions.hex_a1.hex_aa.Def_GreedyUniformity_MixedSpiderBias
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
public import Theorems.hex_26.hex_2c.Thm_GreedyUniformity_sum_choose_mul_mixedSpiderWReal_sq
public import Theorems.hex_f6.hex_a7.Thm_GreedyUniformity_inner_mem_mixedSpiderRelevant_iff
public import Theorems.hex_3f.hex_46.Thm_GreedyUniformity_leaf_mem_mixedSpiderRelevant
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_12.hex_4a.Thm_GreedyUniformity_mem_mixedSpiderArmPattern_iff
public import Theorems.hex_e4.hex_0b.Thm_GreedyUniformity_mixedSpiderArmFlip_center
public import Theorems.hex_34.hex_94.Thm_GreedyUniformity_mixedSpiderArmFlip_leaf
public import Theorems.hex_a8.hex_74.Thm_GreedyUniformity_mixedSpider_adj_center_inner
public import Theorems.hex_d5.hex_8e.Thm_GreedyUniformity_mixedSpider_adj_center_leaf
public import Theorems.hex_ef.hex_3f.Thm_GreedyUniformity_mixedSpider_adj_inner_center
public import Theorems.hex_7d.hex_8d.Thm_GreedyUniformity_mixedSpider_adj_inner_outer_iff
public import Theorems.hex_97.hex_c1.Thm_GreedyUniformity_mixedSpider_adj_leaf_center
public import Theorems.hex_62.hex_ba.Thm_GreedyUniformity_mixedSpider_adj_outer_inner_iff
public import Theorems.hex_dc.hex_5a.Thm_GreedyUniformity_mixedSpider_not_adj_center_outer
public import Theorems.hex_b2.hex_7b.Thm_GreedyUniformity_mixedSpider_not_adj_inner_leaf
public import Theorems.hex_a7.hex_84.Thm_GreedyUniformity_mixedSpider_not_adj_outer_leaf
public import Theorems.hex_4c.hex_50.Thm_GreedyUniformity_outer_mem_mixedSpiderRelevant_iff
attribute [local simp] GreedyUniformity.inner_mem_mixedSpiderRelevant_iff
attribute [local simp] GreedyUniformity.leaf_mem_mixedSpiderRelevant
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_mixedSpiderArmPattern_iff
attribute [local simp] GreedyUniformity.mixedSpiderArmFlip_center
attribute [local simp] GreedyUniformity.mixedSpiderArmFlip_leaf
attribute [local simp] GreedyUniformity.mixedSpider_adj_center_inner
attribute [local simp] GreedyUniformity.mixedSpider_adj_center_leaf
attribute [local simp] GreedyUniformity.mixedSpider_adj_inner_center
attribute [local simp] GreedyUniformity.mixedSpider_adj_inner_outer_iff
attribute [local simp] GreedyUniformity.mixedSpider_adj_leaf_center
attribute [local simp] GreedyUniformity.mixedSpider_adj_outer_inner_iff
attribute [local simp] GreedyUniformity.mixedSpider_not_adj_center_outer
attribute [local simp] GreedyUniformity.mixedSpider_not_adj_inner_leaf
attribute [local simp] GreedyUniformity.mixedSpider_not_adj_outer_leaf
attribute [local simp] GreedyUniformity.outer_mem_mixedSpiderRelevant_iff



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution (k : ℕ) :
    mixedSpiderAbsMomentSum k / (2 ^ k : ℝ) ≤ Real.sqrt (k : ℝ) := by
  let s := Finset.range (k + 1)
  let r : ℕ → ℝ := fun j =>
    (k.choose j : ℝ) * |mixedSpiderWReal k j|
  let f : ℕ → ℝ := fun j => (k.choose j : ℝ)
  let g : ℕ → ℝ := fun j =>
    (k.choose j : ℝ) * mixedSpiderWReal k j ^ 2
  have hcs :
      (∑ j ∈ s, r j) ^ 2 ≤
        (∑ j ∈ s, f j) * ∑ j ∈ s, g j := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    · intro j hj
      dsimp [f]
      positivity
    · intro j hj
      dsimp [g]
      positivity
    · intro j hj
      dsimp [r, f, g]
      rw [mul_pow, sq_abs]
      ring_nf
      exact le_rfl
  have hsumf : (∑ j ∈ s, f j) = (2 ^ k : ℝ) := by
    dsimp [s, f]
    exact_mod_cast Nat.sum_range_choose k
  have hsumg : (∑ j ∈ s, g j) = (k : ℝ) * (2 ^ k : ℝ) := by
    dsimp [s, g]
    exact sum_choose_mul_mixedSpiderWReal_sq k
  have hsums :
      (∑ j ∈ s, r j) = mixedSpiderAbsMomentSum k := by
    rfl
  rw [hsumf, hsumg, hsums] at hcs
  have hN : 0 < (2 ^ k : ℝ) := by positivity
  have hsq :
      (mixedSpiderAbsMomentSum k / (2 ^ k : ℝ)) ^ 2 ≤ (k : ℝ) := by
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hN)).2
    nlinarith
  exact Real.le_sqrt_of_sq_le hsq
end GreedyUniformity
