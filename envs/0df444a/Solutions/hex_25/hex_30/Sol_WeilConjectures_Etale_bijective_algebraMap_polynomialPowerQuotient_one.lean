-- Prove2me | solution 1 for WeilConjectures.Etale.bijective_algebraMap_polynomialPowerQuotient_one
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:47.528689+00:00
-- url     : https://prove2.me/submissions/18b2b422-cfcb-4fa1-8f36-0e01585f4be7

import Mathlib
import Definitions.hex_dc.hex_9b.Def_Polynomial_PolynomialPowerQuotients

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.bijective_algebraMap_polynomialPowerQuotient_one`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace WeilConjectures.Etale

/-- $A\to A[t]/(t)$ is bijective -/
theorem _root_.solution (A : Type) [CommRing A] :
    Function.Bijective (algebraMap A (polynomialPowerQuotient A 1)) := by
  constructor
  · intro a b hab
    have h := (Ideal.Quotient.eq).1 hab
    rw [polynomialPowerIdeal, pow_one, Ideal.mem_span_singleton] at h
    obtain ⟨q, hq⟩ := h
    have hc := congrArg (fun p : A[X] ↦ p.coeff 0) hq
    simp only [Polynomial.coeff_sub, Polynomial.algebraMap_eq, Polynomial.coeff_C_zero,
      Polynomial.coeff_X_mul_zero] at hc
    exact sub_eq_zero.mp hc
  · intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨p.coeff 0, (Ideal.Quotient.eq).2 ?_⟩
    rw [polynomialPowerIdeal, pow_one, Ideal.mem_span_singleton]
    exact ⟨-(p.divX), by
      have := Polynomial.divX_mul_X_add p
      rw [mul_comm] at this
      change C (p.coeff 0) - p = X * -p.divX
      linear_combination this⟩

end WeilConjectures.Etale
end

end
