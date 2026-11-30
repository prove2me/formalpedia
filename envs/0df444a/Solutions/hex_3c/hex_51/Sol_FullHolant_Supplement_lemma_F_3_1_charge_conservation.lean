-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_3_1_charge_conservation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:17.511237+00:00
-- url     : https://prove2.me/submissions/dc800dc7-3258-40a5-9852-d00bfb996454

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset

theorem solution :
    (∀ (r : ℕ) (x : Fin r → Bool),
      2 * ((univ.filter fun i => x i = true).card : ℤ) - r =
        ∑ i, (2 * (if x i then (1 : ℤ) else 0) - 1)) ∧
    (∀ {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
      (endpt : E × Bool → V) (x : E × Bool → Bool),
      (∀ e, x (e, true) = !x (e, false)) →
      ∑ v, ∑ h ∈ univ.filter (fun h => endpt h = v),
        (2 * (if x h then (1 : ℤ) else 0) - 1) = 0) ∧
    (∀ {V : Type} [Fintype V] (q : V → ℤ),
      ((∀ v, 0 ≤ q v) ∨ (∀ v, q v ≤ 0)) → ∑ v, q v = 0 → ∀ v, q v = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r x
    rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, Fintype.card_fin]
    simp
  · intro E V _ _ _ endpt x hx
    rw [sum_fiberwise univ endpt (fun h => 2 * (if x h then (1 : ℤ) else 0) - 1)]
    rw [Fintype.sum_prod_type]
    apply sum_eq_zero
    intro e _
    rw [Fintype.sum_bool, hx e]
    cases x (e, false) <;> simp
  · intro V _ q hs h0 v
    rcases hs with hs | hs
    · exact (sum_eq_zero_iff_of_nonneg (fun i _ => hs i)).mp h0 v (mem_univ v)
    · have h0' : ∑ v, -q v = 0 := by rw [sum_neg_distrib, h0, neg_zero]
      have := (sum_eq_zero_iff_of_nonneg (fun i _ => neg_nonneg.mpr (hs i))).mp h0' v (mem_univ v)
      linarith
