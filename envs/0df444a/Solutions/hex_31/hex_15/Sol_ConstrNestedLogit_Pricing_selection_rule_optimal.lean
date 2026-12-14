-- Prove2me | solution 1 for ConstrNestedLogit.Pricing.selection_rule_optimal
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:04.207501+00:00
-- url     : https://prove2.me/submissions/ca0a1ee9-5771-417a-9124-4eeb965437c2

import Mathlib
import Definitions.hex_be.hex_4a.Def_NestedLogitVariants_LP_Model
import Definitions.hex_67.hex_bb.Def_ConstrNestedLogit_Pricing_Model

open NestedLogitVariants.LP ConstrNestedLogit.Pricing

theorem solution {ι : Type*} {n p : ℕ} (I : Instance ι n) (i : ι)
    (hvnp : I.vnp i = 0) (hv : ∀ j, 0 < I.v i j)
    (prod : Fin n → Fin p) (u : ℝ) (hu : 0 ≤ u) (S : Finset (Fin n))
    (hS : ∀ k : Fin p,
      ((∀ j, prod j = k → coeff I i u j ≤ 0) ∧ S.filter (fun j => prod j = k) = ∅) ∨
      (∃ j, prod j = k ∧ 0 < coeff I i u j ∧
        (∀ j', prod j' = k → coeff I i u j' ≤ coeff I i u j) ∧
        S.filter (fun j' => prod j' = k) = {j})) :
    IsOptimal7 I prod i u S := by
  have hlinear (T : Finset (Fin n)) :
      obj7 I i u T = ∑ k : Fin p, ∑ j ∈ T with prod j = k, coeff I i u j := by
    rw [Finset.sum_fiberwise]
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp [obj7, V, hvnp]
    have hV : 0 < V I i T := by
      rw [V, hvnp, zero_add]
      exact Finset.sum_pos (fun j _ => hv j) hT
    rw [obj7, R, mul_sub, mul_div_cancel₀ _ hV.ne', V, hvnp, zero_add,
      Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [coeff, mul_sub, mul_comm (I.r i j)]
  constructor
  · intro k
    rcases hS k with ⟨_, he⟩ | ⟨j, _, _, _, he⟩ <;> simp [he]
  intro T hT
  rw [hlinear T, hlinear S]
  refine Finset.sum_le_sum fun k _ => ?_
  rcases hS k with ⟨hnonpos, he⟩ | ⟨j, _, hpos, hmax, he⟩
  · rw [he, Finset.sum_empty]
    exact Finset.sum_nonpos fun a ha => hnonpos a (Finset.mem_filter.mp ha).2
  · rw [he, Finset.sum_singleton]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hT k) with hzero | hone
    · rw [Finset.card_eq_zero.mp hzero, Finset.sum_empty]
      exact hpos.le
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hone
      have hamem : a ∈ T.filter (fun x => prod x = k) := by rw [ha]; exact Finset.mem_singleton_self _
      rw [ha, Finset.sum_singleton]
      exact hmax a (Finset.mem_filter.mp hamem).2
