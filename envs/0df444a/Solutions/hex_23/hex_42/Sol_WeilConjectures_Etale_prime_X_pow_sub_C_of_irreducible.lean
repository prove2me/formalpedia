-- Prove2me | solution 1 for WeilConjectures.Etale.prime_X_pow_sub_C_of_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:28.651162+00:00
-- url     : https://prove2.me/submissions/62710745-16f9-44ea-bf52-6813f809e746

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.prime_X_pow_sub_C_of_irreducible`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial IsLocalRing

namespace WeilConjectures.Etale

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  (π : A) (hπ : Irreducible π) (e : ℕ) (he : 0 < e)

include hπ he in

/-- $X^e-\pi$ is prime over a discrete valuation ring -/
theorem _root_.solution : Prime (X ^ e - C π : A[X]) := by
  have hmono : (X ^ e - C π : A[X]).Monic := monic_X_pow_sub_C π he.ne'
  have hmax : maximalIdeal A = Ideal.span {π} := hπ.maximalIdeal_eq
  have hπm : π ∈ maximalIdeal A := by rw [hmax]; exact Ideal.mem_span_singleton_self π
  have hdeg : (X ^ e - C π : A[X]).degree = e := degree_X_pow_sub_C he π
  refine UniqueFactorizationMonoid.irreducible_iff_prime.1 ?_
  refine irreducible_of_eisenstein_criterion (P := maximalIdeal A)
    (Ideal.IsMaximal.isPrime inferInstance) ?_ ?_ ?_ ?_ hmono.isPrimitive
  · rw [hmono.leadingCoeff]; exact (maximalIdeal.isMaximal A).ne_top ∘ (Ideal.eq_top_of_isUnit_mem _ · isUnit_one)
  · intro n hn
    rw [hdeg, Nat.cast_lt] at hn
    simp only [coeff_sub, coeff_X_pow, coeff_C, if_neg hn.ne]
    split_ifs <;> simp [hπm]
  · rw [hdeg]; exact_mod_cast he
  · simp only [coeff_sub, coeff_X_pow, coeff_C, if_neg he.ne, zero_sub, ↓reduceIte,
      Ideal.neg_mem_iff]
    intro h
    rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
    obtain ⟨c, hc⟩ := h
    apply hπ.not_isUnit
    have h1 : π * (π * c) = π * 1 := by rw [mul_one, ← mul_assoc, ← pow_two, ← hc]
    have h2 : π * c = 1 := mul_left_cancel₀ hπ.ne_zero h1
    exact ⟨⟨π, c, h2, by rw [mul_comm]; exact h2⟩, rfl⟩

end WeilConjectures.Etale

end
