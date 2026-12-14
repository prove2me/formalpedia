-- Prove2me | solution 1 for GongMSD.example_5_9
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:31.59626+00:00
-- url     : https://prove2.me/submissions/c0fff340-43a1-43a4-ae61-803077c859c8

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open GongMSD Finset Polynomial
open scoped BigOperators

section

variable {K : Type*} [Field K] [Fintype K]

-- The polynomial has simple roots, and the denominators in Lagrange
-- interpolation all equal one because its derivative is one.
private theorem root_moments (n : ℕ) (hn : 1 < n) (hz : (n : K) = 0)
    (a : K) (s : Finset K) (hs : ∀ y, y ∈ s ↔ y ^ n + y = a)
    (hdvd : X ^ n + (X - C a) ∣ (X ^ Fintype.card K - X : K[X])) :
    s.card = n ∧ ∀ j : ℕ, j ≤ n - 1 →
      ∑ y ∈ s, y ^ j = if j = n - 1 then 1 else 0 := by
  classical
  let P := X ^ n + (X - C a)
  have hlt : (X - C a).degree < (n : WithBot ℕ) := by
    rw [degree_X_sub_C]
    exact_mod_cast hn
  have hm : P.Monic := monic_X_pow_add hlt
  have hdeg : P.natDegree = n := by
    unfold P
    rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    rwa [degree_X_pow]
  have hder : derivative P = 1 := by
    simp only [P, derivative_add, derivative_X_pow, hz, map_zero, zero_mul,
      derivative_sub, derivative_X, derivative_C, sub_zero, zero_add]
  have hne := FiniteField.X_pow_card_sub_X_ne_zero K (Fintype.one_lt_card (α := K))
  have hsplit : P.Splits := by
    have h : (X ^ Fintype.card K - X : K[X]).Splits := by
      rw [← Nat.card_eq_fintype_card]
      exact splits_X_pow_nat_card_sub_X
    exact h.of_dvd hne hdvd
  have hroots : P.roots = s.val := by
    have hle : P.roots ≤ (univ : Finset K).val := by
      rw [← FiniteField.roots_X_pow_card_sub_X]
      exact roots.le_of_dvd hne hdvd
    apply (Multiset.Nodup.ext (Multiset.nodup_of_le hle univ.nodup) s.nodup).mpr
    intro y
    rw [mem_roots hm.ne_zero, IsRoot.def, Finset.mem_val, hs]
    simp only [P, eval_add, eval_pow, eval_X, eval_sub, eval_C, ← add_sub_assoc, sub_eq_zero]
  have hcard : s.card = n := by
    rw [Finset.card_def, ← hroots, ← hsplit.natDegree_eq_card_roots, hdeg]
  refine ⟨hcard, ?_⟩
  intro j hj
  have hltj : (X ^ j : K[X]).degree < (s.card : WithBot ℕ) := by
    rw [degree_X_pow, hcard]
    exact_mod_cast (show j < n by omega)
  have h := Lagrange.coeff_eq_sum (v := id) Function.injective_id.injOn hltj
  calc
    ∑ y ∈ s, y ^ j = (X ^ j : K[X]).coeff (s.card - 1) := by
      rw [h]
      refine sum_congr rfl fun y hy => ?_
      have hprod : (∏ z ∈ s.erase y, (y - z)) = 1 := by
        have he := hsplit.eval_root_derivative hm (x := y) (by rwa [hroots])
        rw [hder, eval_one, hroots] at he
        exact he.symm
      simp only [eval_pow, eval_X, id_eq, hprod, div_one]
    _ = _ := by simp only [coeff_X_pow, hcard, eq_comm]

variable [CharP K 2]

private theorem fiber_dvd (t : ℕ) (hc : Fintype.card K = (2 ^ t) ^ 2) (x : K) :
    let q := 2 ^ t
    X ^ q + (X - C (x ^ (q + 1))) ∣ (X ^ Fintype.card K - X : K[X]) := by
  intro q
  let a := x ^ (q + 1)
  have ha : a ^ q = a := by
    unfold a
    rw [pow_succ, mul_pow, ← pow_mul, ← sq, ← hc, FiniteField.pow_card, mul_comm]
  let P := X ^ q + (X - C a)
  have he : P ^ q - P = X ^ Fintype.card K - X := by
    unfold P
    rw [add_pow_char_pow _ _ 2 t, sub_pow_char_pow _ _ t, ← pow_mul, ← sq,
      ← hc, ← map_pow, ha]
    ring
  rw [← he]
  exact dvd_sub (dvd_pow_self P (by unfold q; positivity)) (dvd_refl P)

private theorem hermitian_moments [DecidableEq K] (t : ℕ) (ht : 1 ≤ t)
    (hc : Fintype.card K = (2 ^ t) ^ 2) :
    let q := 2 ^ t
    let D := Finset.univ.filter fun p : K × K => p.2 ^ q + p.2 = p.1 ^ (q + 1)
    D.card = q ^ 3 ∧
      ∀ i j : ℕ, i ≤ q ^ 2 - 1 → j ≤ q - 1 →
        ∑ p ∈ D, p.1 ^ i * p.2 ^ j = if i = q ^ 2 - 1 ∧ j = q - 1 then 1 else 0 := by
  intro q D
  have hq : 1 < q := Nat.one_lt_pow (by omega) (by decide)
  have hz : (q : K) = 0 := (CharP.cast_eq_zero_iff K 2 q).mpr (dvd_pow_self 2 (by omega))
  let S (x : K) := univ.filter fun y : K => y ^ q + y = x ^ (q + 1)
  have hf (x : K) := root_moments q hq hz (x ^ (q + 1)) (S x)
    (fun y => by simp [S]) (fiber_dvd t hc x)
  constructor
  · calc
      D.card = ∑ x : K, (S x).card := by
        simp only [D, S, card_filter, Fintype.sum_prod_type]
      _ = ∑ _x : K, q := sum_congr rfl fun x _ => (hf x).1
      _ = q ^ 3 := by rw [sum_const, card_univ, smul_eq_mul, hc, pow_succ q 2]
  intro i j hi hj
  have hall := root_moments (Fintype.card K) Fintype.one_lt_card
    (FiniteField.cast_card_eq_zero K) (0 : K) univ
    (fun y => by simp [FiniteField.pow_card, CharTwo.add_self_eq_zero])
    (by rw [map_zero, sub_zero, CharTwo.sub_eq_add])
  have hx := hall.2 i (by rw [hc]; exact hi)
  rw [hc] at hx
  calc
    ∑ p ∈ D, p.1 ^ i * p.2 ^ j = ∑ x : K, x ^ i * ∑ y ∈ S x, y ^ j := by
      simp only [D, S, sum_filter, Fintype.sum_prod_type, mul_sum, mul_ite, mul_zero]
    _ = (∑ x : K, x ^ i) * (if j = q - 1 then 1 else 0) := by
      rw [sum_mul]
      exact sum_congr rfl fun x _ => congrArg (x ^ i * ·) ((hf x).2 j hj)
    _ = _ := by
      rw [hx]
      by_cases h : j = q - 1 <;> simp [h, q]

end

open Classical in
theorem solution (t : ℕ) (ht : 1 ≤ t) :
    let q := 2 ^ t
    let D := Finset.univ.filter fun p : BinField (2 * t) × BinField (2 * t) => p.2 ^ q + p.2 = p.1 ^ (q + 1)
    D.card = q ^ 3 ∧
      ∀ i j : ℕ, i ≤ q ^ 2 - 1 → j ≤ q - 1 →
        ∑ p ∈ D, p.1 ^ i * p.2 ^ j = if i = q ^ 2 - 1 ∧ j = q - 1 then 1 else 0 := by
  apply hermitian_moments (K := BinField (2 * t)) t ht
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (2 * t) (by omega),
    Nat.mul_comm 2 t, Nat.pow_mul]
