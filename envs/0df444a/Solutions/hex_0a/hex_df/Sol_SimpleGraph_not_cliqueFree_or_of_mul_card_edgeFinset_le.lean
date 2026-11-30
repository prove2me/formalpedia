-- Prove2me | solution 1 for SimpleGraph.not_cliqueFree_or_of_mul_card_edgeFinset_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T19:35:20.964867+00:00
-- url     : https://prove2.me/submissions/6467b929-06bd-477c-8beb-54ab948374ad

module
public import Definitions.hex_eb.hex_bb.Def_RamseyReservoir_Bireservoir
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Definitions.hex_c2.hex_92.Def_RamseyReservoir_Book
public import Theorems.hex_f7.hex_11.Thm_SimpleGraph_ContainsBook_not_cliqueFree_or
public import Theorems.hex_d5.hex_70.Thm_SimpleGraph_containsBook_two_of_mul_card_edgeFinset_le
public import Theorems.hex_aa.hex_82.Thm_SimpleGraph_Bireservoir_bluePivot_blue
public import Theorems.hex_e5.hex_9b.Thm_SimpleGraph_Bireservoir_bluePivot_pool
public import Theorems.hex_9b.hex_0a.Thm_SimpleGraph_Bireservoir_bluePivot_red
public import Theorems.hex_fe.hex_0b.Thm_SimpleGraph_Bireservoir_ofPool_blue
public import Theorems.hex_ad.hex_e4.Thm_SimpleGraph_Bireservoir_ofPool_pool
public import Theorems.hex_57.hex_6e.Thm_SimpleGraph_Bireservoir_ofPool_red
public import Theorems.hex_db.hex_a4.Thm_SimpleGraph_Bireservoir_redPivot_blue
public import Theorems.hex_75.hex_0a.Thm_SimpleGraph_Bireservoir_redPivot_pool
public import Theorems.hex_18.hex_a2.Thm_SimpleGraph_Bireservoir_redPivot_red
public import Theorems.hex_b2.hex_c3.Thm_SimpleGraph_Bireservoir_toBlue_pool
public import Theorems.hex_02.hex_03.Thm_SimpleGraph_Bireservoir_toBlue_spine
public import Theorems.hex_09.hex_c6.Thm_SimpleGraph_Bireservoir_toRed_pool
public import Theorems.hex_6e.hex_49.Thm_SimpleGraph_Bireservoir_toRed_spine
public import Theorems.hex_e2.hex_c9.Thm_SimpleGraph_RamseyBound_not_cliqueFree_or
public import Theorems.hex_ac.hex_2f.Thm_SimpleGraph_Reservoir_ofPool_pool
public import Theorems.hex_42.hex_b0.Thm_SimpleGraph_Reservoir_ofPool_spine
public import Theorems.hex_18.hex_89.Thm_SimpleGraph_Reservoir_pivot_pool
public import Theorems.hex_79.hex_8c.Thm_SimpleGraph_Reservoir_pivot_spine
attribute [local simp] SimpleGraph.Bireservoir.bluePivot_blue
attribute [local simp] SimpleGraph.Bireservoir.bluePivot_pool
attribute [local simp] SimpleGraph.Bireservoir.bluePivot_red
attribute [local simp] SimpleGraph.Bireservoir.ofPool_blue
attribute [local simp] SimpleGraph.Bireservoir.ofPool_pool
attribute [local simp] SimpleGraph.Bireservoir.ofPool_red
attribute [local simp] SimpleGraph.Bireservoir.redPivot_blue
attribute [local simp] SimpleGraph.Bireservoir.redPivot_pool
attribute [local simp] SimpleGraph.Bireservoir.redPivot_red
attribute [local simp] SimpleGraph.Bireservoir.toBlue_pool
attribute [local simp] SimpleGraph.Bireservoir.toBlue_spine
attribute [local simp] SimpleGraph.Bireservoir.toRed_pool
attribute [local simp] SimpleGraph.Bireservoir.toRed_spine
attribute [local simp] SimpleGraph.Reservoir.ofPool_pool
attribute [local simp] SimpleGraph.Reservoir.ofPool_spine
attribute [local simp] SimpleGraph.Reservoir.pivot_pool
attribute [local simp] SimpleGraph.Reservoir.pivot_spine



set_option autoImplicit true
@[expose] public section
public section
open Finset
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
variable [Fintype V] [DecidableRel G.Adj]
namespace SimpleGraph
theorem _root_.solution [DecidableEq V] {t r s : ℕ}
    (hE : G.edgeFinset.Nonempty) (h : t * #G.edgeFinset ≤ 3 * #(G.cliqueFinset 3))
    (hR : RamseyBound t r s) : ¬G.CliqueFree (r + 2) ∨ ¬Gᶜ.CliqueFree s :=
  (containsBook_two_of_mul_card_edgeFinset_le hE h).not_cliqueFree_or (by simpa using hR)
end SimpleGraph
