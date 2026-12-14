-- Prove2me | solution 1 for POLY.Polynomial.exists_forall_sub_sum_mem_pow
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:40:05.634075+00:00
-- url     : https://prove2.me/submissions/dbe26ca0-1cee-4bd0-ae10-4d45f3d81291

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Theorems.hex_b0.hex_f2.Thm_POLY_Polynomial_exists_forall_eval_mem_pow
import Theorems.hex_71.hex_87.Thm_POLY_Polynomial_sub_mem_pow_of_eval_mem_pow

set_option autoImplicit false


section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
-/



/-!
# Hensel lifting along a parameter

Algebraic tools for the `𝔭`-adic proof of Hilbert's irreducibility theorem
(`POLY.Irreducibility.HilbertIntegral`).

Let `O` be a commutative ring, `𝔭` a maximal ideal of `O`, `G(t, y) ∈ O[t][y]`, and `r` a simple
root of `G(t₁, y)` modulo `𝔭`. Newton's iteration in the ring `O[u]` with respect to the ideal
`(𝔭, u)` produces a polynomial `B(u)` with `G(t₁ + u, B(u)) ≡ 0` modulo `(𝔭, u)^K`. For
`q ∈ 𝔭` and `s ∈ O` the root `μ` of `G(t₁ + q s, y)` with `μ ≡ r (mod 𝔭)` is therefore congruent
modulo `𝔭^K` to `B(q s) ≡ ∑_{k < K} b_k q^k s^k`, a polynomial of degree less than `K` in `s`.
A matrix whose last column is congruent modulo an ideal to a combination of the other columns
has its determinant in that ideal.

## Main results

* `POLY.Polynomial.exists_sub_mem_and_eval_mem_pow`: Newton's iteration modulo powers of an
  ideal.
* `POLY.Polynomial.sub_mem_pow_of_eval_mem_pow`: uniqueness of a simple root modulo `𝔭^n`.
* `POLY.Polynomial.exists_forall_eval_mem_pow`: Newton's iteration along a parameter.
* `POLY.Polynomial.exists_forall_sub_sum_mem_pow`: the roots of `G(t₁ + q s, y)` in the residue
  class of a simple root of `G(t₁, y)` modulo `𝔭` are congruent modulo `𝔭^K` to the values of a
  polynomial of degree less than `K` in `s`.
* `POLY.Matrix.det_mem_of_forall_sub_sum_mem`: the determinant criterion.
-/


open Polynomial
open scoped Matrix

namespace POLY

namespace Polynomial





/-- A ring homomorphism commutes with evaluation of polynomials. -/
private theorem map_eval_eq {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (p : A[X])
    (x : A) : φ (p.eval x) = (p.map φ).eval (φ x) := by
  rw [eval_map, eval₂_hom]

/-- The value at `q s` of a polynomial `B`, modulo `P^K` for `q ∈ P`, is a polynomial of degree
less than `K` in `s`. -/
private theorem eval_mul_sub_sum_mem_pow {O : Type*} [CommRing O] {P : Ideal O} {q : O}
    (hq : q ∈ P) (B : O[X]) (K : ℕ) (s : O) :
    B.eval (q * s) - ∑ k ∈ Finset.range K, B.coeff k * q ^ k * s ^ k ∈ P ^ K := by
  have hN : B.natDegree < B.natDegree + 1 + K := by omega
  rw [eval_eq_sum_range' hN, ← Finset.sum_range_add_sum_Ico _ (show K ≤ B.natDegree + 1 + K by
    omega)]
  have : ∑ k ∈ Finset.range K, B.coeff k * (q * s) ^ k =
      ∑ k ∈ Finset.range K, B.coeff k * q ^ k * s ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [this, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  have hk : K ≤ k := (Finset.mem_Ico.1 hk).1
  rw [mul_pow, mul_left_comm]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow hq k))

/-- Evaluation at `t₁ + q s` agrees with evaluation at `t₁` modulo an ideal containing `q`. -/
private theorem map_map_evalRingHom_add_mul {R : Type*} [CommRing R] {P : Ideal R} {q : R} (hq : q ∈ P)
    (G : R[X][X]) (t₁ s : R) :
    (G.map (evalRingHom (t₁ + q * s))).map (Ideal.Quotient.mk P) =
      (G.map (evalRingHom t₁)).map (Ideal.Quotient.mk P) := by
  rw [map_map, map_map]
  congr 1
  refine _root_.Polynomial.ringHom_ext (fun a ↦ by simp) ?_
  simp only [RingHom.comp_apply, coe_evalRingHom, eval_X]
  rw [Ideal.Quotient.eq, add_sub_cancel_left]
  exact P.mul_mem_right s hq



/-- **Hensel lifting along a parameter.** Let `𝔭` be a maximal ideal of `O`, `G ∈ O[t][y]`, and
`r` a simple root of `G(t₁, y)` modulo `𝔭`. For `q ∈ 𝔭` and every `K` there are `c₀, …, c_{K-1}`
such that every root `μ` of `G(t₁ + q s, y)` with `μ ≡ r (mod 𝔭)` satisfies
`μ ≡ ∑_{k < K} c_k s^k (mod 𝔭^K)`. -/
theorem _root_.solution {O : Type*} [CommRing O] {P : Ideal O} [P.IsMaximal]
    (G : O[X][X]) {t₁ q r : O} (hq : q ∈ P) (hr : (G.map (evalRingHom t₁)).eval r ∈ P)
    (hr' : (G.derivative.map (evalRingHom t₁)).eval r ∉ P) (K : ℕ) :
    ∃ c : ℕ → O, ∀ s μ : O, μ - r ∈ P → (G.map (evalRingHom (t₁ + q * s))).eval μ = 0 →
      μ - ∑ k ∈ Finset.range K, c k * s ^ k ∈ P ^ K := by
  obtain ⟨B, hB⟩ := exists_forall_eval_mem_pow G hq hr hr' K
  refine ⟨fun k ↦ B.coeff k * q ^ k, fun s μ hμ hroot ↦ ?_⟩
  obtain ⟨hb, hHB⟩ := hB s
  set π := Ideal.Quotient.mk P
  have hd : (G.map (evalRingHom (t₁ + q * s))).derivative.eval (B.eval (q * s)) ∉ P := by
    rw [derivative_map, ← Ideal.Quotient.eq_zero_iff_mem, map_eval_eq,
      map_map_evalRingHom_add_mul hq, Ideal.Quotient.eq.2 hb, ← map_eval_eq]
    exact fun h ↦ hr' (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have h := POLY.Polynomial.sub_mem_pow_of_eval_mem_pow (n := K)
    (by simpa using P.sub_mem hμ hb) (by rw [hroot]; exact Ideal.zero_mem _) hHB hd
  have := Ideal.add_mem _ h (eval_mul_sub_sum_mem_pow hq B K s)
  rwa [sub_add_sub_cancel] at this

end Polynomial

namespace Matrix



end Matrix

end POLY

end
