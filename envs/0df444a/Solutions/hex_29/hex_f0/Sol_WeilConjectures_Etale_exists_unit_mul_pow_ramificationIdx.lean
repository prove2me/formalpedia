-- Prove2me | solution 1 for WeilConjectures.Etale.exists_unit_mul_pow_ramificationIdx
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:27.366815+00:00
-- url     : https://prove2.me/submissions/1a0bec79-f0fe-4495-a25b-2af54122a127

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_unit_mul_pow_ramificationIdx`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open IsLocalRing

namespace WeilConjectures.Etale

/-- $\pi=u\varpi^e$ at a prime with ramification index $e$ -/
theorem _root_.solution {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (q : Ideal S) [q.IsPrime] [IsDomain (Localization.AtPrime q)]
    [IsDiscreteValuationRing (Localization.AtPrime q)]
    (π : R) (hπ : q.under R = Ideal.span {π})
    (ϖ : Localization.AtPrime q) (hϖ : Irreducible ϖ)
    (hπ0 : algebraMap R (Localization.AtPrime q) π ≠ 0) :
    ∃ u : (Localization.AtPrime q)ˣ,
      algebraMap R (Localization.AtPrime q) π = u * ϖ ^ (q.ramificationIdx R) := by
  obtain ⟨k, u, hk⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hπ0 hϖ
  refine ⟨u, ?_⟩
  suffices hke : q.ramificationIdx R = k by rw [hke, hk]
  rw [Ideal.ramificationIdx_def, hπ, Ideal.map_span, Set.image_singleton, hk,
    Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow,
    ← hϖ.maximalIdeal_eq, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  rfl

end WeilConjectures.Etale

end
