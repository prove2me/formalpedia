-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.one_group_minimizer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:41:42.333448+00:00
-- url     : https://prove2.me/submissions/54f68aee-674d-48d8-a20f-8a828ff582a0

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (hc : ∀ e ∈ arcs, 0 ≤ c e) (N : Finset V) (U : ℝ) (hU : 0 < U) (J B : Finset V) (hBN : B ⊆ N)
    (hB : ∀ X : Finset V, X ⊆ N →
      (arcs.sum fun e => if tl e ∉ B ∧ hd e ∈ B then c e else 0) - U * (J ∩ B).card ≤
      (arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) - U * (J ∩ X).card) :
    (∀ t ∈ J, t ∉ B → ∀ S : Finset V, S ⊆ N → t ∈ S →
      U ≤ arcs.sum fun e => if tl e ∉ S ∧ hd e ∈ S then c e else 0) ∧
    (∀ t ∈ J, t ∈ B → ∀ S : Finset V, S ⊆ N → t ∈ S →
      t ∈ S ∩ B ∧ S ∩ B ⊆ B ∧
      (arcs.sum fun e => if tl e ∉ S ∩ B ∧ hd e ∈ S ∩ B then c e else 0) ≤
        arcs.sum fun e => if tl e ∉ S ∧ hd e ∈ S then c e else 0) ∧
    (arcs.sum fun e => if tl e ∉ B ∧ hd e ∈ B then c e else 0) ≤ U * (J ∩ B).card ∧
    ∀ (b : V → ℝ) (η : ℝ), 0 < η →
      (∀ X : Finset V, X ⊆ N →
        η * X.sum b ≤ arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) →
      B.sum b ≤ U / η * (J ∩ B).card := by
  -- nonnegativity of the entering capacity
  have fnn : ∀ X : Finset V, 0 ≤ arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0 := by
    intro X
    apply sum_nonneg
    intro e he
    split_ifs
    · exact hc e he
    · exact le_refl 0
  -- submodularity, checked arc by arc
  have sub : ∀ S T : Finset V,
      (arcs.sum fun e => if tl e ∉ S ∪ T ∧ hd e ∈ S ∪ T then c e else 0) +
      (arcs.sum fun e => if tl e ∉ S ∩ T ∧ hd e ∈ S ∩ T then c e else 0) ≤
      (arcs.sum fun e => if tl e ∉ S ∧ hd e ∈ S then c e else 0) +
      (arcs.sum fun e => if tl e ∉ T ∧ hd e ∈ T then c e else 0) := by
    intro S T
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro e he
    have h0 := hc e he
    by_cases a1 : tl e ∈ S <;> by_cases a2 : tl e ∈ T <;> by_cases b1 : hd e ∈ S <;>
      by_cases b2 : hd e ∈ T <;> simp [mem_union, mem_inter, a1, a2, b1, b2, h0]
  -- Eq. (4): f(S) - f(S ∩ B) ≥ U |J ∩ (S \ B)| for every rooted S
  have eq4 : ∀ S : Finset V, S ⊆ N →
      U * (J ∩ (S \ B)).card ≤
      (arcs.sum fun e => if tl e ∉ S ∧ hd e ∈ S then c e else 0) -
      (arcs.sum fun e => if tl e ∉ S ∩ B ∧ hd e ∈ S ∩ B then c e else 0) := by
    intro S hS
    have h1 := hB (B ∪ S) (union_subset hBN hS)
    have hcard : (J ∩ (B ∪ S)).card = (J ∩ B).card + (J ∩ (S \ B)).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext x; simp only [mem_inter, mem_union, mem_sdiff]; tauto
      · rw [disjoint_left]; intro x hx hx'
        simp only [mem_inter, mem_sdiff] at hx hx'; exact hx'.2.2 hx.2
    have h2 := sub B S
    rw [inter_comm B S] at h2
    rw [hcard] at h1
    push_cast at h1
    linarith
  -- the third claim, by comparison with the empty set
  have third : (arcs.sum fun e => if tl e ∉ B ∧ hd e ∈ B then c e else 0) ≤
      U * (J ∩ B).card := by
    have h := hB ∅ (empty_subset N)
    simp only [notMem_empty, and_false, if_false, sum_const_zero, inter_empty, card_empty,
      Nat.cast_zero, mul_zero, sub_zero] at h
    linarith
  refine ⟨?_, ?_, third, ?_⟩
  · intro t htJ htB S hS htS
    have h := eq4 S hS
    have hpos : 1 ≤ (J ∩ (S \ B)).card := by
      apply Nat.one_le_iff_ne_zero.mpr
      apply Finset.card_ne_zero.mpr
      exact ⟨t, mem_inter.mpr ⟨htJ, mem_sdiff.mpr ⟨htS, htB⟩⟩⟩
    have h1 : U ≤ U * (J ∩ (S \ B)).card := by
      have : (1 : ℝ) ≤ (J ∩ (S \ B)).card := by exact_mod_cast hpos
      nlinarith
    have := fnn (S ∩ B)
    linarith
  · intro t _ htB S hS htS
    refine ⟨mem_inter.mpr ⟨htS, htB⟩, inter_subset_right, ?_⟩
    have h := eq4 S hS
    have : 0 ≤ U * ((J ∩ (S \ B)).card : ℝ) := mul_nonneg hU.le (by positivity)
    linarith
  · intro b η hη hcond
    have h := hcond B hBN
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]
    linarith
