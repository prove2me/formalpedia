-- Prove2me | solution 1 for GreedyUniformity.inv_two_pow_sq_le_four_div_order_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:41:59.182281+00:00
-- url     : https://prove2.me/submissions/cb387b45-5017-41c9-8d94-e51c3846d031

module
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Definitions.hex_bb.hex_65.Def_GreedyUniformity_MixedSpiderOrderAsymptotic
public import Theorems.hex_3e.hex_81.Thm_GreedyUniformity_mixedSpiderTunedOrder_le_two_mul_two_pow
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
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution
    {k : ℕ} (hk : 0 < k) :
    1 / (2 ^ k : ℝ) ^ 2 ≤
      4 / (mixedSpiderTunedOrder k : ℝ) ^ 2 := by
  have hNpos : 0 < (2 ^ k : ℝ) := by positivity
  have hnpos : 0 < (mixedSpiderTunedOrder k : ℝ) := by
    unfold mixedSpiderTunedOrder
    positivity
  have hnle :
      (mixedSpiderTunedOrder k : ℝ) ≤ 2 * (2 ^ k : ℝ) := by
    exact_mod_cast mixedSpiderTunedOrder_le_two_mul_two_pow hk
  have hsq :
      (mixedSpiderTunedOrder k : ℝ) ^ 2 ≤
        4 * (2 ^ k : ℝ) ^ 2 := by
    nlinarith [sq_nonneg
      ((mixedSpiderTunedOrder k : ℝ) - 2 * (2 ^ k : ℝ))]
  apply (le_div_iff₀ (sq_pos_of_pos hnpos)).2
  calc
    (1 / (2 ^ k : ℝ) ^ 2) *
        (mixedSpiderTunedOrder k : ℝ) ^ 2 =
        (mixedSpiderTunedOrder k : ℝ) ^ 2 /
          (2 ^ k : ℝ) ^ 2 := by ring
    _ ≤ 4 := by
      exact (div_le_iff₀ (sq_pos_of_pos hNpos)).2 (by
        simpa [mul_comm] using hsq)
end GreedyUniformity
