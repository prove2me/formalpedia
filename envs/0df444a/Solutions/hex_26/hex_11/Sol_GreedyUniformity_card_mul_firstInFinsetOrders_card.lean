-- Prove2me | solution 1 for GreedyUniformity.card_mul_firstInFinsetOrders_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:02:53.37389+00:00
-- url     : https://prove2.me/submissions/1072e9e3-840b-4b11-b945-18e2a357455e

module
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Mathlib.Order.WellFounded
public import Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
public import Theorems.hex_7e.hex_f1.Thm_GreedyUniformity_firstInFinset_mem
public import Theorems.hex_7c.hex_0d.Thm_GreedyUniformity_firstInFinsetOrders_card_eq
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    (R : Finset V) (hR : R.Nonempty) (a : V) (ha : a ∈ R) :
    R.card * (firstInFinsetOrders R hR a).card =
      (vertexOrders (V := V)).card := by
  classical
  have hpart :
      (vertexOrders (V := V)).card =
        ∑ b ∈ R, (firstInFinsetOrders R hR b).card := by
    simpa [firstInFinsetOrders] using
      (Finset.card_eq_sum_card_fiberwise
        (f := firstInFinset R hR)
        (s := vertexOrders (V := V))
        (t := R)
        (by
          intro order horder
          exact firstInFinset_mem R hR order))
  calc
    R.card * (firstInFinsetOrders R hR a).card =
        ∑ b ∈ R, (firstInFinsetOrders R hR a).card := by
          simp
    _ = ∑ b ∈ R, (firstInFinsetOrders R hR b).card := by
          apply Finset.sum_congr rfl
          intro b hb
          rw [firstInFinsetOrders_card_eq hR ha hb]
    _ = (vertexOrders (V := V)).card := hpart.symm
end GreedyUniformity
