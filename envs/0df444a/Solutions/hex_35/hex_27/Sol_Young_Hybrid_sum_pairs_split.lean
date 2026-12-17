-- Prove2me | solution 1 for Young.Hybrid.sum_pairs_split
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:06:07.998988+00:00
-- url     : https://prove2.me/submissions/8044011d-9f54-45e5-aecd-e49481ed453c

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
import Theorems.hex_16.hex_ed.Thm_Young_Hybrid_outer_mul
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

theorem qO_ne_zero (q₁ q₂ : ℕ) : qO q₁ q₂ ≠ 0 := fpart_ne_zero _ _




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

/-- `q₁ = q₁' X₁`. -/
theorem qO_mul_oX₁ {q₁ q₂ : ℕ} (h₁ : q₁ ≠ 0) : qO q₁ q₂ * oX₁ (outer q₁ q₂) = q₁ := by
  refine Nat.eq_of_factorization_eq (mul_ne_zero (qO_ne_zero _ _) (oX₁_outer_ne_zero _ _)) h₁
    fun p ↦ ?_
  rw [Nat.factorization_mul (qO_ne_zero _ _) (oX₁_outer_ne_zero _ _), Finsupp.add_apply,
    fac_qO, fac_oX₁]
  split_ifs <;> omega

/-- `q₂ = q₂' X₂`. -/
theorem qO_mul_oX₂ {q₁ q₂ : ℕ} (h₂ : q₂ ≠ 0) : qO q₂ q₁ * oX₂ (outer q₁ q₂) = q₂ := by
  refine Nat.eq_of_factorization_eq (mul_ne_zero (qO_ne_zero _ _) (oX₂_outer_ne_zero _ _)) h₂
    fun p ↦ ?_
  rw [Nat.factorization_mul (qO_ne_zero _ _) (oX₂_outer_ne_zero _ _), Finsupp.add_apply,
    fac_qO, fac_oX₂]
  split_ifs <;> omega

theorem coprime_qO_X {q₁ q₂ : ℕ} :
    Nat.Coprime (qO q₁ q₂) (oX₁ (outer q₁ q₂) * oX₂ (outer q₁ q₂)) := by
  rw [coprime_iff_factorization (qO_ne_zero _ _)
    (mul_ne_zero (oX₁_outer_ne_zero _ _) (oX₂_outer_ne_zero _ _))]
  intro p
  rw [Nat.factorization_mul (oX₁_outer_ne_zero _ _) (oX₂_outer_ne_zero _ _), Finsupp.add_apply,
    fac_qO, fac_oX₁, fac_oX₂]
  split_ifs <;> omega

theorem coprime_qO_X' {q₁ q₂ : ℕ} :
    Nat.Coprime (qO q₂ q₁) (oX₁ (outer q₁ q₂) * oX₂ (outer q₁ q₂)) := by
  rw [coprime_iff_factorization (qO_ne_zero _ _)
    (mul_ne_zero (oX₁_outer_ne_zero _ _) (oX₂_outer_ne_zero _ _))]
  intro p
  rw [Nat.factorization_mul (oX₁_outer_ne_zero _ _) (oX₂_outer_ne_zero _ _), Finsupp.add_apply,
    fac_qO, fac_oX₁, fac_oX₂]
  split_ifs <;> omega

theorem coprime_qO_qO {q₁ q₂ : ℕ} : Nat.Coprime (qO q₁ q₂) (qO q₂ q₁) := by
  rw [coprime_iff_factorization (qO_ne_zero _ _) (qO_ne_zero _ _)]
  intro p
  rw [fac_qO, fac_qO]
  split_ifs <;> omega







end Young.Hybrid



open Finset
open Young
open Young.Hybrid

open scoped Classical in
/-- **Definition 4.10 as a re-indexing**:
`Σ_{q₁ ∈ A} Σ_{q₂ ∈ B} F(q₁, q₂) = Σ_o Σ_{(a, b) admissible} F(a X₁(o), b X₂(o))`. -/
theorem solution {M : Type*} [AddCommMonoid M] (A B : Finset ℕ) (hA : 0 ∉ A)
    (hB : 0 ∉ B) (F : ℕ → ℕ → M) :
    ∑ q₁ ∈ A, ∑ q₂ ∈ B, F q₁ q₂ =
      ∑ o ∈ (A ×ˢ B).image (fun x ↦ outer x.1 x.2),
        ∑ x ∈ (Icc 1 (A.sup id) ×ˢ Icc 1 (B.sup id)).filter (validInner A B o),
          F (x.1 * oX₁ o) (x.2 * oX₂ o) := by
  rw [← sum_product' (f := F)]
  have hmaps : ∀ x ∈ A ×ˢ B, (fun x : ℕ × ℕ ↦ outer x.1 x.2) x ∈
      (A ×ˢ B).image (fun x ↦ outer x.1 x.2) := fun x hx ↦ mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun o ho ↦ ?_
  obtain ⟨⟨q₁, q₂⟩, h0, rfl⟩ := mem_image.1 ho
  rw [mem_product] at h0
  refine sum_nbij' (fun x ↦ (qO x.1 x.2, qO x.2 x.1))
    (fun y ↦ (y.1 * oX₁ (outer q₁ q₂), y.2 * oX₂ (outer q₁ q₂))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x₁, x₂⟩ hx
    rw [mem_filter, mem_product] at hx
    obtain ⟨⟨hx₁, hx₂⟩, ho'⟩ := hx
    simp only at ho' ⊢
    have h₁ : x₁ ≠ 0 := fun h ↦ hA (h ▸ hx₁)
    have h₂ : x₂ ≠ 0 := fun h ↦ hB (h ▸ hx₂)
    rw [← ho']
    have e₁ := qO_mul_oX₁ (q₂ := x₂) h₁
    have e₂ := qO_mul_oX₂ (q₁ := x₁) h₂
    have l₁ : qO x₁ x₂ ≤ A.sup id := by
      calc qO x₁ x₂ ≤ x₁ := Nat.le_of_dvd (Nat.pos_of_ne_zero h₁) ⟨_, e₁.symm⟩
        _ ≤ A.sup id := le_sup (f := id) hx₁
    have l₂ : qO x₂ x₁ ≤ B.sup id := by
      calc qO x₂ x₁ ≤ x₂ := Nat.le_of_dvd (Nat.pos_of_ne_zero h₂) ⟨_, e₂.symm⟩
        _ ≤ B.sup id := le_sup (f := id) hx₂
    rw [mem_filter, mem_product, mem_Icc, mem_Icc]
    refine ⟨⟨⟨Nat.one_le_iff_ne_zero.2 (qO_ne_zero _ _), l₁⟩,
      ⟨Nat.one_le_iff_ne_zero.2 (qO_ne_zero _ _), l₂⟩⟩, ?_, ?_, coprime_qO_X, coprime_qO_X',
      coprime_qO_qO⟩
    · simp only; rw [e₁]; exact hx₁
    · simp only; rw [e₂]; exact hx₂
  · rintro ⟨y₁, y₂⟩ hy
    rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hy
    obtain ⟨⟨⟨hy₁, -⟩, ⟨hy₂, -⟩⟩, hA', hB', hc₁, hc₂, hc⟩ := hy
    rw [mem_filter, mem_product]
    exact ⟨⟨hA', hB'⟩, (outer_mul (by omega) (by omega) hc₁ hc₂ hc).1⟩
  · rintro ⟨x₁, x₂⟩ hx
    rw [mem_filter, mem_product] at hx
    obtain ⟨⟨hx₁, hx₂⟩, ho'⟩ := hx
    simp only at ho' ⊢
    rw [← ho', qO_mul_oX₁ (fun h ↦ hA (h ▸ hx₁)), qO_mul_oX₂ (fun h ↦ hB (h ▸ hx₂))]
  · rintro ⟨y₁, y₂⟩ hy
    rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hy
    obtain ⟨⟨⟨hy₁, -⟩, ⟨hy₂, -⟩⟩, -, -, hc₁, hc₂, hc⟩ := hy
    obtain ⟨-, e₁, e₂⟩ := outer_mul (by omega) (by omega) hc₁ hc₂ hc
    simp only [e₁, e₂]
  · rintro ⟨x₁, x₂⟩ hx
    rw [mem_filter, mem_product] at hx
    obtain ⟨⟨hx₁, hx₂⟩, ho'⟩ := hx
    simp only at ho' ⊢
    rw [← ho', qO_mul_oX₁ (fun h ↦ hA (h ▸ hx₁)), qO_mul_oX₂ (fun h ↦ hB (h ▸ hx₂))]
