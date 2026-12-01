-- Prove2me | Definitions.hex_dd.hex_bd.Def_GreedyUniformity_MixedSpiderMIS
-- name    : GreedyUniformity_MixedSpiderMIS
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T19:05:06.56422+00:00
-- url     : https://prove2.me/theorems/ddbd2270-b173-5d58-9009-92cd967ceb37
-- title:
--   Mixed Spider MIS
-- statement:
--   Definitions and structural lemmas for Mixed Spider MIS, from jfairfaxball-348 (jfairfaxball-348/Greedy-Uniformity-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned Greedy uniformity on finite trees: K1/K2 characterization and mixed-spider bias bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMIS.lean

module
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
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
@[expose] public section
namespace GreedyUniformity
open MixedSpiderVertex
section MixedSpiderMIS
variable {k l : ℕ}
noncomputable def mixedSpiderCenterSet (k l : ℕ) :
    Finset (MixedSpiderVertex k l) := by
  classical
  exact Finset.univ.filter fun v =>
    match v with
    | .center => True
    | .outer _ => True
    | _ => False
noncomputable def mixedSpiderNoncenterSet
    (S : Finset (Fin k)) : Finset (MixedSpiderVertex k l) := by
  classical
  exact Finset.univ.filter fun v =>
    match v with
    | .center => False
    | .inner i => i ∈ S
    | .outer i => i ∉ S
    | .leaf _ => True
@[simp] theorem center_mem_mixedSpiderCenterSet :
    (center : MixedSpiderVertex k l) ∈ mixedSpiderCenterSet k l := by
  simp [mixedSpiderCenterSet]
@[simp] theorem inner_not_mem_mixedSpiderCenterSet (i : Fin k) :
    inner i ∉ mixedSpiderCenterSet k l := by
  simp [mixedSpiderCenterSet]
@[simp] theorem outer_mem_mixedSpiderCenterSet (i : Fin k) :
    outer i ∈ mixedSpiderCenterSet k l := by
  simp [mixedSpiderCenterSet]
@[simp] theorem leaf_not_mem_mixedSpiderCenterSet (r : Fin l) :
    leaf r ∉ mixedSpiderCenterSet k l := by
  simp [mixedSpiderCenterSet]
@[simp] theorem center_not_mem_mixedSpiderNoncenterSet (S : Finset (Fin k)) :
    (center : MixedSpiderVertex k l) ∉ mixedSpiderNoncenterSet (l := l) S := by
  simp [mixedSpiderNoncenterSet]
@[simp] theorem inner_mem_mixedSpiderNoncenterSet_iff
    (S : Finset (Fin k)) (i : Fin k) :
    inner i ∈ mixedSpiderNoncenterSet (l := l) S ↔ i ∈ S := by
  simp [mixedSpiderNoncenterSet]
@[simp] theorem outer_mem_mixedSpiderNoncenterSet_iff
    (S : Finset (Fin k)) (i : Fin k) :
    outer i ∈ mixedSpiderNoncenterSet (l := l) S ↔ i ∉ S := by
  simp [mixedSpiderNoncenterSet]
@[simp] theorem leaf_mem_mixedSpiderNoncenterSet
    (S : Finset (Fin k)) (r : Fin l) :
    leaf r ∈ mixedSpiderNoncenterSet (l := l) S := by
  simp [mixedSpiderNoncenterSet]
@[simp] theorem mixedSpider_adj_outer_iff (x : MixedSpiderVertex k l) (i : Fin k) :
    (mixedSpider k l).Adj x (outer i) ↔ x = inner i := by
  cases x <;> simp [mixedSpider, mixedSpiderRel, eq_comm]
@[simp] theorem mixedSpider_adj_leaf_iff (x : MixedSpiderVertex k l) (r : Fin l) :
    (mixedSpider k l).Adj x (leaf r) ↔ x = center := by
  cases x <;> simp [mixedSpider, mixedSpiderRel]
@[simp] theorem mixedSpider_adj_inner_iff (x : MixedSpiderVertex k l) (i : Fin k) :
    (mixedSpider k l).Adj x (inner i) ↔ x = center ∨ x = outer i := by
  cases x <;> simp [mixedSpider, mixedSpiderRel, eq_comm]
theorem mixedSpiderNoncenterSet_injective :
    Function.Injective (mixedSpiderNoncenterSet (k := k) (l := l)) := by
  intro S T hST
  ext i
  have hmem := congrArg (fun I : Finset (MixedSpiderVertex k l) => inner i ∈ I) hST
  simpa using hmem
noncomputable def mixedSpiderNoncenterEmbedding :
    Finset (Fin k) ↪ Finset (MixedSpiderVertex k l) :=
  ⟨mixedSpiderNoncenterSet (k := k) (l := l),
    mixedSpiderNoncenterSet_injective (k := k) (l := l)⟩
end MixedSpiderMIS
end GreedyUniformity


