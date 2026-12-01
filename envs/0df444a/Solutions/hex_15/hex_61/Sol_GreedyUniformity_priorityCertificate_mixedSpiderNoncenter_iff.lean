-- Prove2me | solution 1 for GreedyUniformity.priorityCertificate_mixedSpiderNoncenter_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:08:34.040016+00:00
-- url     : https://prove2.me/submissions/f93b1582-e699-4c9e-8a63-f18b87248aae

module
public import Definitions.hex_86.hex_02.Def_GreedyUniformity_MixedSpiderTuned
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_ac.hex_81.Thm_GreedyUniformity_mixedSpiderNoncenterSet_maximal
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
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    (hl : 0 < l) (S : Finset (Fin k))
    (order : List (MixedSpiderVertex k l)) :
    PriorityCertificate (mixedSpider k l)
        (mixedSpiderNoncenterSet (l := l) S) order ↔
      MixedSpiderNoncenterOrderCertificate S order := by
  constructor
  · rintro ⟨horder, hmax, hprio⟩
    refine ⟨horder, ?_, ?_, ?_⟩
    · intro i hi
      have hout : outer i ∉ mixedSpiderNoncenterSet (l := l) S := by
        simpa using hi
      rcases hprio hout with ⟨u, hu, hadj, hprec⟩
      have huEq : u = inner i := (mixedSpider_adj_outer_iff u i).1 hadj
      simpa [huEq] using hprec
    · intro i hi
      have hin : inner i ∉ mixedSpiderNoncenterSet (l := l) S := by
        simpa using hi
      rcases hprio hin with ⟨u, hu, hadj, hprec⟩
      rcases (mixedSpider_adj_inner_iff u i).1 hadj with huEq | huEq
      · subst u
        simpa using hu
      · simpa [huEq] using hprec
    · have hc : (center : MixedSpiderVertex k l) ∉
          mixedSpiderNoncenterSet (l := l) S := by simp
      rcases hprio hc with ⟨u, hu, hadj, hprec⟩
      cases u with
      | center => simpa using hu
      | inner i =>
          right
          have hi : i ∈ S := by simpa using hu
          exact ⟨i, hi, hprec⟩
      | outer i =>
          exfalso
          exact (mixedSpider_not_adj_center_outer (k := k) (l := l) i)
            ((mixedSpider k l).adj_symm hadj)
      | leaf r =>
          left
          exact ⟨r, hprec⟩
  · rintro ⟨horder, hinner, houter, hcenter⟩
    refine ⟨horder, mixedSpiderNoncenterSet_maximal hl S, ?_⟩
    intro w hw
    cases w with
    | center =>
        rcases hcenter with ⟨r, hr⟩ | ⟨i, hi, hprec⟩
        · exact ⟨leaf r, by simp, by simp, hr⟩
        · exact ⟨inner i, by simpa using hi, by simp, hprec⟩
    | inner i =>
        by_cases hi : i ∈ S
        · exact (hw (by simpa using hi)).elim
        · exact ⟨outer i, by simpa using hi, by simp, houter i hi⟩
    | outer i =>
        by_cases hi : i ∈ S
        · exact ⟨inner i, by simpa using hi, by simp, hinner i hi⟩
        · exact (hw (by simpa using hi)).elim
    | leaf r =>
        exact (hw (by simp)).elim
end GreedyUniformity
