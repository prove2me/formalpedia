-- Prove2me | solution 1 for TransvCZAlmostGood.observation_5_61
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:07:46.316646+00:00
-- url     : https://prove2.me/submissions/32adef96-69b1-4240-be81-78d8ebb61f55

import Mathlib
import Definitions.hex_d0.hex_06.Def_TransvCZAlmostGood_RSGrid

open TransvCZAlmostGood

theorem solution {F : Type} [Field F] [Fintype F] [CharP F 2] (n m : ℕ) (β : Fin n → F)
    (hβ : Function.Injective β) (lam : Fin n → F)
    (hlam : ∀ a, lam a = (∏ b ∈ Finset.univ.erase a, (β a - β b))⁻¹) :
    (∀ d : ℕ, d + 2 ≤ n → ∑ a, lam a * β a ^ d = 0) ∧
    (3 * m ≤ n + 1 → ∀ i j k : Fin m,
      ∑ a, β a ^ (i : ℕ) * β a ^ (j : ℕ) * β a ^ (k : ℕ) * lam a = 0) ∧
    (2 * m < n + 1 → ∀ (s : ℕ) (h' : Matrix (Fin s) (Fin n) F),
      Submodule.span F (Set.range h') = GoodQLTC.dualCode (schur (rsCode β m) (rsCode β m)) →
      ∀ (i j : Fin m) (l : Fin s), ∑ a, β a ^ (i : ℕ) * β a ^ (j : ℕ) * h' l a * 1 = 0) := by
  -- Part 1: the divided-difference identity, via the coefficient of `X^(n-1)` in the
  -- Lagrange interpolation of `X^d`.
  have part1 : ∀ d : ℕ, d + 2 ≤ n → ∑ a, lam a * β a ^ d = 0 := by
    intro d hd
    have hdeg : ((Polynomial.X : Polynomial F) ^ d).degree
        < ((Finset.univ : Finset (Fin n)).card : WithBot ℕ) := by
      rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast (by omega : d < n)
    have h := Lagrange.coeff_eq_sum (s := (Finset.univ : Finset (Fin n))) (v := β)
      hβ.injOn hdeg
    rw [Finset.card_univ, Fintype.card_fin, Polynomial.coeff_X_pow,
      if_neg (by omega)] at h
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at h
    rw [h]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [hlam a, div_eq_mul_inv, mul_comm]
  refine ⟨part1, ?_, ?_⟩
  · -- Part 2: the exponent `i + j + k ≤ 3m - 3 ≤ n - 2`.
    intro hm i j k
    have hi := i.isLt
    have hj := j.isLt
    have hk := k.isLt
    have hsum := part1 ((i : ℕ) + j + k) (by omega)
    rw [← hsum]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [pow_add, pow_add]
    ring
  · -- Part 3: `β^i ∗ β^j ∈ C ∗ C` and every row of `h'` lies in `(C ∗ C)^⊥`.
    intro _ s h' hspan i j l
    have hmem : h' l ∈ GoodQLTC.dualCode (schur (rsCode β m) (rsCode β m)) := by
      rw [← hspan]
      exact Submodule.subset_span ⟨l, rfl⟩
    have hmem' : ∀ x ∈ schur (rsCode β m) (rsCode β m), x ⬝ᵥ h' l = 0 := hmem
    have hu : (fun a => β a ^ (i : ℕ) * β a ^ (j : ℕ)) ∈ schur (rsCode β m) (rsCode β m) := by
      apply Submodule.subset_span
      exact ⟨fun a => β a ^ (i : ℕ), Submodule.subset_span ⟨i, rfl⟩,
        fun a => β a ^ (j : ℕ), Submodule.subset_span ⟨j, rfl⟩, rfl⟩
    have h0 := hmem' _ hu
    simpa [dotProduct, mul_one] using h0
