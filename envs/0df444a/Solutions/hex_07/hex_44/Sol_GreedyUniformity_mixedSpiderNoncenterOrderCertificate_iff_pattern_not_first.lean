-- Prove2me | solution 1 for GreedyUniformity.mixedSpiderNoncenterOrderCertificate_iff_pattern_not_first
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:15:12.710798+00:00
-- url     : https://prove2.me/submissions/f293fcec-7f15-4ac5-9e86-a2151283e67f

module
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
public import Definitions.hex_80.hex_2e.Def_GreedyUniformity_MixedSpiderFibreCount
public import Theorems.hex_dc.hex_69.Thm_GreedyUniformity_mixedSpiderArmPattern_eq_iff
public import Theorems.hex_65.hex_64.Thm_GreedyUniformity_firstRelevant_center_iff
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
public import Theorems.hex_28.hex_ba.Thm_GreedyUniformity_not_precedes_reverse_of_isVertexOrder
public import Theorems.hex_4c.hex_50.Thm_GreedyUniformity_outer_mem_mixedSpiderRelevant_iff
public import Theorems.hex_7c.hex_77.Thm_GreedyUniformity_precedes_reverse_iff_not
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
open MixedSpiderVertex
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    (S : Finset (Fin k)) {order : List (MixedSpiderVertex k l)} :
    MixedSpiderNoncenterOrderCertificate S order ↔
      IsVertexOrder order ∧
        mixedSpiderArmPattern order = S ∧
        firstInFinset (mixedSpiderRelevant (l := l) S)
          (mixedSpiderRelevant_nonempty S) order ≠ center := by
  constructor
  · rintro ⟨horder, hforward, hreverse, hcenter⟩
    have hpat :
        mixedSpiderArmPattern order = S :=
      (mixedSpiderArmPattern_eq_iff horder).2 ⟨hforward, hreverse⟩
    refine ⟨horder, hpat, ?_⟩
    intro hfirst
    have hcf := (firstRelevant_center_iff horder hpat).1 hfirst
    rcases hcenter with ⟨r, hrc⟩ | ⟨i, hi, hic⟩
    · exact (not_precedes_reverse_of_isVertexOrder horder
        (by simp : (center : MixedSpiderVertex k l) ≠ leaf r)
        (hcf.1 r)) hrc
    · exact (not_precedes_reverse_of_isVertexOrder horder
        (by simp : (center : MixedSpiderVertex k l) ≠ inner i)
        (hcf.2 i hi)) hic
  · rintro ⟨horder, hpat, hnotfirst⟩
    rcases (mixedSpiderArmPattern_eq_iff horder).1 hpat with
      ⟨hforward, hreverse⟩
    refine ⟨horder, hforward, hreverse, ?_⟩
    by_contra hno
    push_neg at hno
    have hleaf :
        ∀ r : Fin l, Precedes order center (leaf r) := by
      intro r
      exact (precedes_reverse_iff_not horder
        (by simp : (leaf r : MixedSpiderVertex k l) ≠ center)).2
        (hno.1 r)
    have hinner :
        ∀ i ∈ S, Precedes order center (inner i) := by
      intro i hi
      exact (precedes_reverse_iff_not horder
        (by simp : (inner i : MixedSpiderVertex k l) ≠ center)).2
        (hno.2 i hi)
    exact hnotfirst ((firstRelevant_center_iff horder hpat).2
      ⟨hleaf, hinner⟩)
end GreedyUniformity
