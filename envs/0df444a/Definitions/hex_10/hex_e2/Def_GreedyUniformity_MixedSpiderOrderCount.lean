-- Prove2me | Definitions.hex_10.hex_e2.Def_GreedyUniformity_MixedSpiderOrderCount
-- name    : GreedyUniformity_MixedSpiderOrderCount
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T19:07:22.624547+00:00
-- url     : https://prove2.me/theorems/10e2cfd0-fd22-541a-a2b0-d951c1dcb35f
-- title:
--   Mixed Spider Order Count
-- statement:
--   Definitions and structural lemmas for Mixed Spider Order Count, from jfairfaxball-348 (jfairfaxball-348/Greedy-Uniformity-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned Greedy uniformity on finite trees: K1/K2 characterization and mixed-spider bias bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean

module
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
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
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
section ArmFlip
variable {k l : ℕ}
def mixedSpiderArmFlip (D : Finset (Fin k)) :
    Equiv.Perm (MixedSpiderVertex k l) where
  toFun
    | .center => .center
    | .inner i => if i ∈ D then .outer i else .inner i
    | .outer i => if i ∈ D then .inner i else .outer i
    | .leaf r => .leaf r
  invFun
    | .center => .center
    | .inner i => if i ∈ D then .outer i else .inner i
    | .outer i => if i ∈ D then .inner i else .outer i
    | .leaf r => .leaf r
  left_inv x := by
    cases x with
    | center => rfl
    | inner i => by_cases hi : i ∈ D <;> simp [hi]
    | outer i => by_cases hi : i ∈ D <;> simp [hi]
    | leaf r => rfl
  right_inv x := by
    cases x with
    | center => rfl
    | inner i => by_cases hi : i ∈ D <;> simp [hi]
    | outer i => by_cases hi : i ∈ D <;> simp [hi]
    | leaf r => rfl
noncomputable def mixedSpiderArmPattern
    (order : List (MixedSpiderVertex k l)) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i => Precedes order (inner i) (outer i)
noncomputable def mixedSpiderOrientationOrders
    (S : Finset (Fin k)) :
    Finset (List (MixedSpiderVertex k l)) := by
  classical
  exact (vertexOrders (V := MixedSpiderVertex k l)).filter fun order =>
    mixedSpiderArmPattern order = S
end ArmFlip
end GreedyUniformity


