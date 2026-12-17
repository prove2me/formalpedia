-- Prove2me | solution 1 for Nishibuchi2026.O_matrix_det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T23:16:36.943487+00:00
-- url     : https://prove2.me/submissions/8fe758b9-effe-4b19-ac7b-49ea57624437

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
set_option autoImplicit false

/-!
# Nishibuchi (2026), "Infinitude of non-Wall-Sun-Sun primes": proved items

arXiv:2612.24870. Proofs written independently for this formalization.
-/

set_option autoImplicit false

open Finset Polynomial intervalIntegral

namespace Nishibuchi2026

/-- Degree bound for the products `∏_{l ≠ i} (X² - a_l²)`. -/
theorem natDegree_prod_erase_le {K : Type*} [Field K] {m : ℕ} (a : Fin m → K) (i : Fin m) :
    (∏ l ∈ univ.erase i, (X ^ 2 - C (a l ^ 2))).natDegree ≤ 2 * (m - 1) := by
  refine (natDegree_prod_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ 2 fun l _ => ?_).trans ?_
  · refine (natDegree_sub_le _ _).trans ?_
    simp only [natDegree_X_pow, natDegree_C]
    omega
  · rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul]
    omega

/-- Evaluating the product at `a_k` kills every term with `i ≠ k`. -/
theorem prod_erase_eval_self_ne_zero {K : Type*} [Field K] {m : ℕ} (a : Fin m → K)
    (ha : Function.Injective a) (haa : ∀ i j, a i + a j ≠ 0) (k : Fin m) :
    ∏ l ∈ univ.erase k, (a k ^ 2 - a l ^ 2) ≠ 0 := by
  rw [prod_ne_zero_iff]
  intro l hl
  have hlk : l ≠ k := ne_of_mem_erase hl
  have h1 : a k - a l ≠ 0 := sub_ne_zero.mpr fun h => hlk (ha h).symm
  have h2 := haa k l
  have : a k ^ 2 - a l ^ 2 = (a k - a l) * (a k + a l) := by ring
  rw [this]
  exact mul_ne_zero h1 h2

theorem prod_erase_eval_other {K : Type*} [Field K] {m : ℕ} (a : Fin m → K) (i k : Fin m)
    (hik : i ≠ k) : ∏ l ∈ univ.erase i, (a k ^ 2 - a l ^ 2) = 0 :=
  prod_eq_zero (mem_erase.mpr ⟨hik.symm, mem_univ k⟩) (sub_self _)

theorem O_matrix_det_ne_zero_arch {K : Type*} [Field K] {m : ℕ} (a t : Fin m → K)
    (ha : Function.Injective a) (haa : ∀ i j, a i + a j ≠ 0)
    (ht : Function.Injective t) (htt : ∀ i j, t i + t j ≠ 0)
    (hta : ∀ i j, t i ^ 2 ≠ a j ^ 2) :
    (Matrix.of fun i j => O (a i) 1 (t j)).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hcol : ∀ j, ∑ i, c i * O (a i) 1 (t j) = 0 := by
    intro j
    have := congrFun hc j
    simpa [Matrix.vecMul, dotProduct] using this
  set P : K[X] := ∑ i, C (c i * 2) * (X * ∏ l ∈ univ.erase i, (X ^ 2 - C (a l ^ 2))) with hP
  -- evaluation of `P` at a point away from the poles
  have hev : ∀ x : K, (∀ i, x ^ 2 ≠ a i ^ 2) →
      P.eval x = (∏ l, (x ^ 2 - a l ^ 2)) * ∑ i, c i * O (a i) 1 x := by
    intro x hx
    simp only [hP, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_pow, eval_X,
      mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_prod_erase univ (fun l => x ^ 2 - a l ^ 2) (mem_univ i)]
    have hxa : x + a i ≠ 0 := fun h => hx i (by
      have : x = -a i := eq_neg_of_add_eq_zero_left h
      rw [this]; ring)
    have hxb : x - a i ≠ 0 := fun h => hx i (by rw [sub_eq_zero.mp h])
    have hE : O (a i) 1 x * (x ^ 2 - a i ^ 2) = 2 * x := by
      simp only [O, pow_one]
      field_simp
      ring
    calc c i * 2 * (x * ∏ l ∈ univ.erase i, (x ^ 2 - a l ^ 2))
        = c i * (O (a i) 1 x * (x ^ 2 - a i ^ 2)) * ∏ l ∈ univ.erase i, (x ^ 2 - a l ^ 2) := by
          rw [hE]; ring
      _ = _ := by ring
  have hneg : ∀ x : K, P.eval (-x) = -P.eval x := by
    intro x
    simp only [hP, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_pow, eval_X,
      neg_sq, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => by ring
  -- `P` vanishes at the `2m` points `± t j`
  let f : Fin m ⊕ Fin m → K := Sum.elim t (fun j => -t j)
  have hf : Function.Injective f := by
    rintro (i | i) (j | j) h <;> simp only [f, Sum.elim_inl, Sum.elim_inr, neg_inj] at h
    · rw [ht h]
    · exact absurd (by rw [h]; ring) (htt i j)
    · exact absurd (by rw [← h]; ring) (htt i j)
    · rw [ht h]
  have hroot : ∀ s, P.eval (f s) = 0 := by
    rintro (j | j)
    · simp only [f, Sum.elim_inl]
      rw [hev _ (fun i => hta j i), hcol j, mul_zero]
    · simp only [f, Sum.elim_inr]
      rw [hneg, hev _ (fun i => hta j i), hcol j, mul_zero, neg_zero]
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact absurd (_root_.funext fun i => Fin.elim0 i) hc0
    · exact h
  have hdeg : P.natDegree < Fintype.card (Fin m ⊕ Fin m) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    have : P.natDegree ≤ 1 + 2 * (m - 1) :=
      natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans
          (add_le_add natDegree_X_le (natDegree_prod_erase_le a i)))
    omega
  have hP0 : P = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hf hroot hdeg
  apply hc0
  ext k
  have hk : P.eval (a k) = 0 := by rw [hP0, eval_zero]
  simp only [hP, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_pow, eval_X] at hk
  rw [sum_eq_single k (fun i _ hik => by rw [prod_erase_eval_other a i k hik, mul_zero, mul_zero])
    (fun h => absurd (mem_univ k) h)] at hk
  have h2 : 2 * a k ≠ 0 := by
    have := haa k k
    intro h; apply this; linear_combination h
  have h3 := prod_erase_eval_self_ne_zero a ha haa k
  have h4 : c k * 2 * (a k * ∏ l ∈ univ.erase k, (a k ^ 2 - a l ^ 2)) =
      (c k) * ((2 * a k) * ∏ l ∈ univ.erase k, (a k ^ 2 - a l ^ 2)) := by ring
  rw [h4] at hk
  rcases mul_eq_zero.mp hk with h | h
  · simpa using h
  · exact absurd h (mul_ne_zero h2 h3)

end Nishibuchi2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Nishibuchi2026 in
theorem solution {K : Type*} [Field K] {m : ℕ} (a t : Fin m → K)
    (ha : Function.Injective a) (haa : ∀ i j, a i + a j ≠ 0)
    (ht : Function.Injective t) (htt : ∀ i j, t i + t j ≠ 0)
    (hta : ∀ i j, t i ^ 2 ≠ a j ^ 2) :
    (Matrix.of fun i j => O (a i) 1 (t j)).det ≠ 0 := by
  apply Nishibuchi2026.O_matrix_det_ne_zero_arch <;> assumption
