-- Prove2me | solution 1 for GreedyUniformity.bias_mixedSpider_tuned_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:20:08.540899+00:00
-- url     : https://prove2.me/submissions/2291db7a-a7ca-4b03-bbf2-74bed1912764

module
public import Definitions.hex_33.hex_b1.Def_GreedyUniformity_MixedSpiderProbability
public import Definitions.hex_a1.hex_aa.Def_GreedyUniformity_MixedSpiderBias
public import Theorems.hex_7a.hex_c7.Thm_GreedyUniformity_mixedSpider_uniform_denominator
public import Theorems.hex_43.hex_5c.Thm_GreedyUniformity_bias_eq_zero_iff_greedyLawEqUniform
public import Theorems.hex_93.hex_96.Thm_GreedyUniformity_greedyLawEqUniform_iff_on_maximal
public import Theorems.hex_11.hex_66.Thm_GreedyUniformity_greedyProb_mixedSpiderNoncenter
public import Theorems.hex_f6.hex_a7.Thm_GreedyUniformity_inner_mem_mixedSpiderRelevant_iff
public import Theorems.hex_3f.hex_46.Thm_GreedyUniformity_leaf_mem_mixedSpiderRelevant
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_12.hex_4a.Thm_GreedyUniformity_mem_mixedSpiderArmPattern_iff
public import Theorems.hex_e4.hex_0b.Thm_GreedyUniformity_mixedSpiderArmFlip_center
public import Theorems.hex_34.hex_94.Thm_GreedyUniformity_mixedSpiderArmFlip_leaf
public import Theorems.hex_cd.hex_43.Thm_GreedyUniformity_mixedSpiderNoncenterFormula_tuned_sub_uniform
public import Theorems.hex_ac.hex_81.Thm_GreedyUniformity_mixedSpiderNoncenterSet_maximal
public import Theorems.hex_f7.hex_9d.Thm_GreedyUniformity_mixedSpiderTunedL_pos
public import Theorems.hex_5c.hex_73.Thm_GreedyUniformity_mixedSpiderUniformMass_eq
public import Theorems.hex_a8.hex_74.Thm_GreedyUniformity_mixedSpider_adj_center_inner
public import Theorems.hex_d5.hex_8e.Thm_GreedyUniformity_mixedSpider_adj_center_leaf
public import Theorems.hex_ef.hex_3f.Thm_GreedyUniformity_mixedSpider_adj_inner_center
public import Theorems.hex_7d.hex_8d.Thm_GreedyUniformity_mixedSpider_adj_inner_outer_iff
public import Theorems.hex_97.hex_c1.Thm_GreedyUniformity_mixedSpider_adj_leaf_center
public import Theorems.hex_62.hex_ba.Thm_GreedyUniformity_mixedSpider_adj_outer_inner_iff
public import Theorems.hex_dc.hex_5a.Thm_GreedyUniformity_mixedSpider_not_adj_center_outer
public import Theorems.hex_b2.hex_7b.Thm_GreedyUniformity_mixedSpider_not_adj_inner_leaf
public import Theorems.hex_a7.hex_84.Thm_GreedyUniformity_mixedSpider_not_adj_outer_leaf
public import Theorems.hex_7d.hex_d9.Thm_GreedyUniformity_mixedSpider_tuned_A_add_W_pos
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
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    {k : ℕ} (hk : 0 < k) :
    0 < bias (mixedSpider k (mixedSpiderTunedL k)) := by
  have hW : mixedSpiderW k 0 ≠ 0 := by
    have hkQ : (k : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hk)
    simpa [mixedSpiderW] using (neg_ne_zero.mpr hkQ)
  have hA : mixedSpiderA k ≠ 0 := by
    unfold mixedSpiderA
    positivity
  have hAW :
      mixedSpiderA k + mixedSpiderW k 0 ≠ 0 :=
    ne_of_gt (mixedSpider_tuned_A_add_W_pos
      (k := k) (j := 0) (Nat.zero_le k))
  have hN : (2 ^ k : ℚ) ≠ 0 := by positivity
  have hdev :=
    mixedSpiderNoncenterFormula_tuned_sub_uniform
      (k := k) (j := 0) hk (Nat.zero_le k)
  have hsubne :
      mixedSpiderNoncenterFormula k (mixedSpiderTunedL k) 0 -
          mixedSpiderUniformMass k ≠ 0 := by
    rw [mixedSpiderUniformMass_eq, hdev]
    exact div_ne_zero hW
      (mul_ne_zero (mul_ne_zero hN hA) hAW)
  have hneq :
      mixedSpiderNoncenterFormula k (mixedSpiderTunedL k) 0 ≠
        mixedSpiderUniformMass k :=
    sub_ne_zero.mp hsubne
  have hbne :
      bias (mixedSpider k (mixedSpiderTunedL k)) ≠ 0 := by
    intro hb
    have hLaw :=
      (bias_eq_zero_iff_greedyLawEqUniform
        (mixedSpider k (mixedSpiderTunedL k))).1 hb
    have hmax :=
      mixedSpiderNoncenterSet_maximal
        (mixedSpiderTunedL_pos k) (∅ : Finset (Fin k))
    have heq :=
      (greedyLawEqUniform_iff_on_maximal
        (mixedSpider k (mixedSpiderTunedL k))).1 hLaw
        (mixedSpiderNoncenterSet
          (l := mixedSpiderTunedL k) (∅ : Finset (Fin k))) hmax
    rw [greedyProb_mixedSpiderNoncenter
      (mixedSpiderTunedL_pos k) (∅ : Finset (Fin k))] at heq
    rw [mixedSpider_uniform_denominator
      (k := k) (l := mixedSpiderTunedL k) (mixedSpiderTunedL_pos k)] at heq
    simp only [Finset.card_empty] at heq
    exact hneq heq
  have hnonneg :
      0 ≤ bias (mixedSpider k (mixedSpiderTunedL k)) := by
    unfold bias
    positivity
  exact lt_of_le_of_ne hnonneg (Ne.symm hbne)
end GreedyUniformity
