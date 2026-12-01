-- Prove2me | solution 1 for GreedyUniformity.mixedSpiderRelevant_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:13:15.538723+00:00
-- url     : https://prove2.me/submissions/74530120-5cef-49c0-8521-203c493e778f

module
public import Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
public import Definitions.hex_10.hex_e2.Def_GreedyUniformity_MixedSpiderOrderCount
public import Definitions.hex_c0.hex_ae.Def_GreedyUniformity_MixedSpiderRelevant
public import Theorems.hex_f6.hex_a7.Thm_GreedyUniformity_inner_mem_mixedSpiderRelevant_iff
public import Theorems.hex_4c.hex_50.Thm_GreedyUniformity_outer_mem_mixedSpiderRelevant_iff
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


attribute [local simp] GreedyUniformity.inner_mem_mixedSpiderRelevant_iff
attribute [local simp] GreedyUniformity.outer_mem_mixedSpiderRelevant_iff
attribute [local simp] GreedyUniformity.leaf_mem_mixedSpiderRelevant

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    (S : Finset (Fin k)) :
    (mixedSpiderRelevant (l := l) S).card =
      l + 2 * S.card + 1 := by
  classical
  let A :=
    S.map (mixedSpiderInnerEmbedding (k := k) (l := l))
  let B :=
    S.map (mixedSpiderOuterEmbedding (k := k) (l := l))
  let C :=
    (Finset.univ : Finset (Fin l)).map
      (mixedSpiderLeafEmbedding (k := k) (l := l))
  have hc : (center : MixedSpiderVertex k l) ∉ A ∪ (B ∪ C) := by
    intro h
    rw [Finset.mem_union, Finset.mem_union] at h
    rcases h with hA | hB | hC
    · rcases Finset.mem_map.1 hA with ⟨i, hiS, hi⟩
      change inner i = center at hi
      cases hi
    · rcases Finset.mem_map.1 hB with ⟨i, hiS, hi⟩
      change outer i = center at hi
      cases hi
    · rcases Finset.mem_map.1 hC with ⟨r, hr, hri⟩
      change leaf r = center at hri
      cases hri
  have hA : Disjoint A (B ∪ C) := by
    rw [Finset.disjoint_left]
    intro x hxA hxBC
    rcases Finset.mem_map.1 hxA with ⟨i, hiS, hix⟩
    rcases Finset.mem_union.1 hxBC with hxB | hxC
    · rcases Finset.mem_map.1 hxB with ⟨j, hjS, hjx⟩
      change inner i = x at hix
      change outer j = x at hjx
      have hbad : inner i = outer j := hix.trans hjx.symm
      cases hbad
    · rcases Finset.mem_map.1 hxC with ⟨r, hr, hrx⟩
      change inner i = x at hix
      change leaf r = x at hrx
      have hbad : inner i = leaf r := hix.trans hrx.symm
      cases hbad
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro x hxB hxC
    rcases Finset.mem_map.1 hxB with ⟨i, hiS, hix⟩
    rcases Finset.mem_map.1 hxC with ⟨r, hr, hrx⟩
    change outer i = x at hix
    change leaf r = x at hrx
    have hbad : outer i = leaf r := hix.trans hrx.symm
    cases hbad
  change (insert center (A ∪ (B ∪ C))).card =
    l + 2 * S.card + 1
  rw [Finset.card_insert_of_notMem hc,
    Finset.card_union_of_disjoint hA,
    Finset.card_union_of_disjoint hBC]
  simp [A, B, C]
  omega
end GreedyUniformity
