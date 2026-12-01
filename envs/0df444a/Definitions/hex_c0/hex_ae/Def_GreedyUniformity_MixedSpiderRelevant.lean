-- Prove2me | Definitions.hex_c0.hex_ae.Def_GreedyUniformity_MixedSpiderRelevant
-- name    : GreedyUniformity_MixedSpiderRelevant
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T19:10:11.585898+00:00
-- url     : https://prove2.me/theorems/c0aee95d-c08d-5f6e-9bc6-3f316bf47658
-- title:
--   Mixed Spider Relevant
-- statement:
--   Definitions and structural lemmas for Mixed Spider Relevant, from jfairfaxball-348 (jfairfaxball-348/Greedy-Uniformity-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned Greedy uniformity on finite trees: K1/K2 characterization and mixed-spider bias bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderRelevant.lean

module
public import Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
public import Definitions.hex_10.hex_e2.Def_GreedyUniformity_MixedSpiderOrderCount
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


set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace GreedyUniformity
open MixedSpiderVertex
section Relevant
variable {k l : ℕ}
def mixedSpiderInnerEmbedding : Fin k ↪ MixedSpiderVertex k l where
  toFun := inner
  inj' := by
    intro i j h
    exact MixedSpiderVertex.inner.inj h
def mixedSpiderOuterEmbedding : Fin k ↪ MixedSpiderVertex k l where
  toFun := outer
  inj' := by
    intro i j h
    exact MixedSpiderVertex.outer.inj h
def mixedSpiderLeafEmbedding : Fin l ↪ MixedSpiderVertex k l where
  toFun := leaf
  inj' := by
    intro r s h
    exact MixedSpiderVertex.leaf.inj h
noncomputable def mixedSpiderRelevant
    (S : Finset (Fin k)) : Finset (MixedSpiderVertex k l) := by
  classical
  exact insert center
    ((S.map mixedSpiderInnerEmbedding) ∪
      ((S.map mixedSpiderOuterEmbedding) ∪
        ((Finset.univ : Finset (Fin l)).map mixedSpiderLeafEmbedding)))
@[simp] theorem center_mem_mixedSpiderRelevant
    (S : Finset (Fin k)) :
    (center : MixedSpiderVertex k l) ∈ mixedSpiderRelevant (l := l) S := by
  classical
  simp [mixedSpiderRelevant]
theorem mixedSpiderRelevant_nonempty
    (S : Finset (Fin k)) :
    (mixedSpiderRelevant (l := l) S).Nonempty :=
  ⟨center, center_mem_mixedSpiderRelevant S⟩
end Relevant
end GreedyUniformity


