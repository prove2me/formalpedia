-- Prove2me | solution 1 for ExactLearningSeparation678.Randomized.fact_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:42:02.045788+00:00
-- url     : https://prove2.me/submissions/056f5b27-f0de-410a-b756-144a03112bf6

import Definitions.hex_2a.hex_28.Def_ExactLearningSeparation678_Randomized_Construction

open Classical
set_option autoImplicit false

namespace ExactLearningSeparation678.Randomized.Fact33

open Polynomial

lemma card_F (m : Size) : Fintype.card (F m) = (t m) ^ 6 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 (6 * m.val) (by have := m.property; omega)]
  simp only [t]; rw [← pow_mul]; ring_nf

lemma t_pos (m : Size) : 0 < t m := by simp only [t]; positivity

lemma lower_degree_lt (m : Size) (a : Coeff m) :
    degree (∑ j : Fin (t m), C (a j) * X ^ j.val) < (t m : WithBot ℕ) := by
  have : (∑ j : Fin (t m), C (a j) * X ^ j.val) ∈ degreeLT (F m) (t m) := by
    apply Submodule.sum_mem
    intro j _
    rw [mem_degreeLT]
    calc degree (C (a j) * X ^ j.val) ≤ (j.val : WithBot ℕ) := degree_C_mul_X_pow_le _ _
      _ < (t m : WithBot ℕ) := by exact_mod_cast j.isLt
  exact mem_degreeLT.1 this

lemma degree_poly (m : Size) (a : Coeff m) : degree (polynomial m a) = (t m : WithBot ℕ) := by
  unfold polynomial
  rw [degree_add_eq_left_of_degree_lt] <;> rw [degree_X_pow]
  exact lower_degree_lt m a

lemma natDegree_poly (m : Size) (a : Coeff m) : natDegree (polynomial m a) = t m :=
  natDegree_eq_of_degree_eq_some (degree_poly m a)

lemma eval_fiber_le (m : Size) (a : Coeff m) (w : F m) :
    (Finset.univ.filter (fun y => (polynomial m a).eval y = w)).card ≤ t m := by
  have hdeg : 0 < degree (polynomial m a) := by
    rw [degree_poly]; exact_mod_cast t_pos m
  have hne : polynomial m a - C w ≠ 0 := by
    intro h
    have : degree (polynomial m a - C w) = degree (polynomial m a) := by
      rw [sub_eq_add_neg, ← C_neg]; exact degree_add_C hdeg
    rw [h, degree_zero] at this
    rw [← this] at hdeg; exact absurd hdeg (by simp)
  calc (Finset.univ.filter (fun y => (polynomial m a).eval y = w)).card
      ≤ (polynomial m a - C w).roots.toFinset.card := by
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_C, hy, sub_self]
    _ ≤ Multiset.card (polynomial m a - C w).roots := Multiset.toFinset_card_le _
    _ ≤ natDegree (polynomial m a) := card_roots_sub_C' hdeg
    _ = t m := natDegree_poly m a

lemma trunc_fiber_card (m : Size) (z : Label m) :
    (Finset.univ.filter (fun v => trunc m v = z)).card = (t m) ^ 4 := by
  -- trunc is a surjective additive homomorphism
  let h : F m →+ Label m :=
    { toFun := trunc m
      map_zero' := by funext i; simp [trunc]
      map_add' := by intro v w; funext i; simp [trunc] }
  have hsurj : Function.Surjective (trunc m) := by
    intro z
    refine ⟨(binaryBasis m).equivFun.symm
      (fun i => if hi : i.val < 2 * m.val then z ⟨i.val, hi⟩ else 0), ?_⟩
    funext i
    simp only [trunc]
    have : (binaryBasis m).repr ((binaryBasis m).equivFun.symm
        (fun i => if hi : i.val < 2 * m.val then z ⟨i.val, hi⟩ else 0)) =
        (binaryBasis m).equivFun ((binaryBasis m).equivFun.symm
        (fun i => if hi : i.val < 2 * m.val then z ⟨i.val, hi⟩ else 0)) := rfl
    rw [this, LinearEquiv.apply_symm_apply]
    simp [i.isLt]
  have hall : ∀ z' : Label m, (Finset.univ.filter (fun v => trunc m v = z')).card =
      (Finset.univ.filter (fun v => trunc m v = 0)).card := by
    intro z'
    have := AddMonoidHom.card_fiber_eq_of_mem_range h (hsurj z') (hsurj 0)
    convert this using 2 <;> rfl
  have hsum : Fintype.card (F m) = ∑ z' : Label m,
      (Finset.univ.filter (fun v => trunc m v = z')).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ _)
  have hL : Fintype.card (Label m) = (t m) ^ 2 := by
    simp only [Label, Fintype.card_fun, ZMod.card, Fintype.card_fin, t]
    rw [← pow_mul]; ring_nf
  simp only [hall, Finset.sum_const, Finset.card_univ, hL, card_F, smul_eq_mul] at hsum
  rw [hall z]
  have ht := t_pos m
  have : (t m) ^ 6 = (t m) ^ 2 * (t m) ^ 4 := by ring
  rw [this] at hsum
  exact (Nat.eq_of_mul_eq_mul_left (by positivity) hsum).symm

lemma pTrunc_fiber_le (m : Size) (a : Coeff m) (z : Label m) :
    (Finset.univ.filter (fun y => pTrunc m a y = z)).card ≤ (t m) ^ 5 := by
  have hsub : (Finset.univ.filter (fun y => pTrunc m a y = z)) ⊆
      (Finset.univ.filter (fun v => trunc m v = z)).biUnion
        (fun w => Finset.univ.filter (fun y => (polynomial m a).eval y = w)) := by
    intro y hy
    have hy' : trunc m ((polynomial m a).eval y) = z := by
      have := (Finset.mem_filter.1 hy).2; simpa [pTrunc] using this
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨_, hy', rfl⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ w ∈ (Finset.univ.filter (fun v => trunc m v = z)),
          (Finset.univ.filter (fun y => (polynomial m a).eval y = w)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ w ∈ (Finset.univ.filter (fun v => trunc m v = z)), t m :=
        Finset.sum_le_sum (fun w _ => eval_fiber_le m a w)
    _ = (t m) ^ 4 * t m := by rw [Finset.sum_const, trunc_fiber_card, smul_eq_mul]
    _ = (t m) ^ 5 := by ring

end ExactLearningSeparation678.Randomized.Fact33

open ExactLearningSeparation678.Randomized ExactLearningSeparation678.Randomized.Fact33 in
theorem solution (m : Size) (a : Coeff m) :
    (∀ z : Label m, (Finset.univ.filter (fun y => pTrunc m a y = z)).card ≤ (t m) ^ 5) ∧
    ∃ y y' : F m, pTrunc m a y ≠ pTrunc m a y'  := by
  refine ⟨pTrunc_fiber_le m a, ?_⟩
  by_contra hc
  push Not at hc
  have hall : (Finset.univ.filter (fun y => pTrunc m a y = pTrunc m a 0)) = Finset.univ := by
    ext y; simp [hc y 0]
  have h := pTrunc_fiber_le m a (pTrunc m a 0)
  rw [hall, Finset.card_univ, card_F] at h
  have ht : 2 ≤ t m := by
    have := m.property; simp only [t]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m.val := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : (t m) ^ 5 < (t m) ^ 6 := Nat.pow_lt_pow_right (by omega) (by norm_num)
  omega
