-- Prove2me | solution 1 for Young.Hybrid.outer_mul
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:01:44.190029+00:00
-- url     : https://prove2.me/submissions/06340759-e5db-4509-be2c-7b8d0c441804

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Theorems.hex_62.hex_ef.Thm_Young_Hybrid_coprime_iff_factorization
import Theorems.hex_aa.hex_33.Thm_Young_Hybrid_fac_qM
import Theorems.hex_27.hex_b6.Thm_Young_Hybrid_fac_qO
import Theorems.hex_cc.hex_8c.Thm_Young_Hybrid_fac_qP
import Theorems.hex_d3.hex_a9.Thm_Young_Hybrid_fac_qR
import Theorems.hex_4e.hex_b5.Thm_Young_Hybrid_fpart_ne_zero
import Theorems.hex_b7.hex_cc.Thm_Young_Hybrid_qM_ne_zero
import Theorems.hex_be.hex_30.Thm_Young_Hybrid_qP_ne_zero
import Theorems.hex_66.hex_a4.Thm_Young_Hybrid_qR_ne_zero
import Mathlib

/-!
# The local splitting of a pair of moduli (Theorem 1.5, stage C: Definition 4.10)

For `q₁, q₂ ≥ 1` and a prime `p` write `v₁ = v_p(q₁)`, `v₂ = v_p(q₂)`. Definition 4.10 splits
`q₁ = q₁' q₁⁺ q₁⁻ r` by the local type of each prime of `q₁`:

* `q₁'` (`qO q₁ q₂`): the primes with `v₂ = 0`;
* `q₁⁺` (`qP q₁ q₂`): the primes with `0 < v₂ < v₁`;
* `q₁⁻` (`qM q₁ q₂`): the primes with `v₁ < v₂`;
* `r` (`qR q₁ q₂`): the primes with `v₁ = v₂`,

and symmetrically for `q₂`. The *outer tuple* is `(q₁⁺, q₁⁻, q₂⁺, q₂⁻, r)`; with
`X₁ = q₁⁺ q₁⁻ r` and `X₂ = q₂⁺ q₂⁻ r` we have `qᵢ = qᵢ' Xᵢ`.

The main result `sum_pairs_split` re-indexes a double sum over `(q₁, q₂)` as a sum over outer
tuples `o` and over pairs `(a, b)` with `(a, X₁X₂) = (b, X₁X₂) = (a, b) = 1`, via
`(q₁, q₂) = (a X₁, b X₂)`. The only coupling between `a` and `b` left is `(a, b) = 1`.
-/

open Finset

namespace Young.Hybrid



















section valuations

variable {q₁ q₂ : ℕ} (p : ℕ)






end valuations






theorem oX₁_outer_ne_zero (q₁ q₂ : ℕ) : oX₁ (outer q₁ q₂) ≠ 0 := by
  simp only [oX₁, outer]
  exact mul_ne_zero (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)) (qR_ne_zero _ _)

theorem oX₂_outer_ne_zero (q₁ q₂ : ℕ) : oX₂ (outer q₁ q₂) ≠ 0 := by
  simp only [oX₂, outer]
  exact mul_ne_zero (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)) (qR_ne_zero _ _)

theorem fac_oX₁ {q₁ q₂ : ℕ} (p : ℕ) : (oX₁ (outer q₁ q₂)).factorization p =
    if 0 < q₂.factorization p then q₁.factorization p else 0 := by
  simp only [oX₁, outer]
  rw [Nat.factorization_mul (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)) (qR_ne_zero _ _),
    Nat.factorization_mul (qP_ne_zero _ _) (qM_ne_zero _ _)]
  simp only [Finsupp.add_apply, fac_qP, fac_qM, fac_qR]
  split_ifs <;> omega

theorem fac_oX₂ {q₁ q₂ : ℕ} (p : ℕ) : (oX₂ (outer q₁ q₂)).factorization p =
    if 0 < q₁.factorization p then q₂.factorization p else 0 := by
  simp only [oX₂, outer]
  rw [Nat.factorization_mul (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)) (qR_ne_zero _ _),
    Nat.factorization_mul (qP_ne_zero _ _) (qM_ne_zero _ _)]
  simp only [Finsupp.add_apply, fac_qP, fac_qM, fac_qR]
  split_ifs <;> omega

















end Young.Hybrid



open Finset
open Young
open Young.Hybrid

/-- **The fibres of the outer tuple**: if `(a, X₁X₂) = (b, X₁X₂) = (a, b) = 1`, then
`(a X₁, b X₂)` has the same outer tuple as `(q₁, q₂)`, and its coprime parts are `a` and `b`. -/
theorem solution {q₁ q₂ a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hax : Nat.Coprime a (oX₁ (outer q₁ q₂) * oX₂ (outer q₁ q₂)))
    (hbx : Nat.Coprime b (oX₁ (outer q₁ q₂) * oX₂ (outer q₁ q₂))) (hab : Nat.Coprime a b) :
    outer (a * oX₁ (outer q₁ q₂)) (b * oX₂ (outer q₁ q₂)) = outer q₁ q₂ ∧
      qO (a * oX₁ (outer q₁ q₂)) (b * oX₂ (outer q₁ q₂)) = a ∧
      qO (b * oX₂ (outer q₁ q₂)) (a * oX₁ (outer q₁ q₂)) = b := by
  have hX₁ := oX₁_outer_ne_zero q₁ q₂
  have hX₂ := oX₂_outer_ne_zero q₁ q₂
  have hX := mul_ne_zero hX₁ hX₂
  rw [coprime_iff_factorization ha hX] at hax
  rw [coprime_iff_factorization hb hX] at hbx
  rw [coprime_iff_factorization ha hb] at hab
  have v₁ : ∀ p, (a * oX₁ (outer q₁ q₂)).factorization p =
      a.factorization p + if 0 < q₂.factorization p then q₁.factorization p else 0 := fun p ↦ by
    rw [Nat.factorization_mul ha hX₁, Finsupp.add_apply, fac_oX₁]
  have v₂ : ∀ p, (b * oX₂ (outer q₁ q₂)).factorization p =
      b.factorization p + if 0 < q₁.factorization p then q₂.factorization p else 0 := fun p ↦ by
    rw [Nat.factorization_mul hb hX₂, Finsupp.add_apply, fac_oX₂]
  have hx : ∀ p, (oX₁ (outer q₁ q₂) * oX₂ (outer q₁ q₂)).factorization p =
      (if 0 < q₂.factorization p then q₁.factorization p else 0) +
        (if 0 < q₁.factorization p then q₂.factorization p else 0) := fun p ↦ by
    rw [Nat.factorization_mul hX₁ hX₂, Finsupp.add_apply, fac_oX₁, fac_oX₂]
  generalize oX₁ (outer q₁ q₂) = X₁ at *
  generalize oX₂ (outer q₁ q₂) = X₂ at *
  refine ⟨?_, ?_, ?_⟩
  · simp only [outer, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · refine Nat.eq_of_factorization_eq (fpart_ne_zero _ _) (fpart_ne_zero _ _) fun p ↦ ?_
      simp only [fac_qO, fac_qP, fac_qM, fac_qR, v₁, v₂] at *
      have h1 := hax p; have h2 := hbx p; have h3 := hab p
      rw [hx] at h1 h2
      split_ifs at * <;> omega
  · refine Nat.eq_of_factorization_eq (fpart_ne_zero _ _) ha fun p ↦ ?_
    simp only [fac_qO, fac_qP, fac_qM, fac_qR, v₁, v₂] at *
    have h1 := hax p; have h2 := hbx p; have h3 := hab p
    rw [hx] at h1 h2
    split_ifs at * <;> omega
  · refine Nat.eq_of_factorization_eq (fpart_ne_zero _ _) hb fun p ↦ ?_
    simp only [fac_qO, fac_qP, fac_qM, fac_qR, v₁, v₂] at *
    have h1 := hax p; have h2 := hbx p; have h3 := hab p
    rw [hx] at h1 h2
    split_ifs at * <;> omega
