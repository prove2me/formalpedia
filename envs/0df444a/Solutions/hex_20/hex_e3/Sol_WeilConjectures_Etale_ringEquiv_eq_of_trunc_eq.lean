-- Prove2me | solution 1 for WeilConjectures.Etale.ringEquiv_eq_of_trunc_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:59.18292+00:00
-- url     : https://prove2.me/submissions/5d1c0cfc-ecc2-4a69-89ed-0c8d5686322c

import Mathlib
import Definitions.hex_dc.hex_9b.Def_Polynomial_PolynomialPowerQuotients

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ringEquiv_eq_of_trunc_eq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open Polynomial

namespace WeilConjectures.Etale

/-- Isomorphisms to $A[[t]]$ are determined by their truncations -/
theorem _root_.solution {A C : Type} [CommRing A] [CommRing C]
    (e₁ e₂ : C ≃+* PowerSeries A)
    (h : ∀ n z, Ideal.Quotient.mk (polynomialPowerIdeal A n) (PowerSeries.trunc n (e₁ z)) =
      Ideal.Quotient.mk (polynomialPowerIdeal A n) (PowerSeries.trunc n (e₂ z))) :
    e₁ = e₂ := by
  ext z n
  have hz := h (n + 1) z
  rw [Ideal.Quotient.eq, polynomialPowerIdeal, Ideal.mem_span_singleton] at hz
  obtain ⟨q, hq⟩ := hz
  have hc := congrArg (fun p : A[X] ↦ p.coeff n) hq
  simp only [Polynomial.coeff_sub, PowerSeries.coeff_trunc, Nat.lt_succ_self, if_true] at hc
  rw [Polynomial.coeff_X_pow_mul', if_neg (by omega)] at hc
  exact sub_eq_zero.mp hc

end WeilConjectures.Etale
end

end
