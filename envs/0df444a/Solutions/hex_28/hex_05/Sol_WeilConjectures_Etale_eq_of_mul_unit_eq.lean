-- Prove2me | solution 1 for WeilConjectures.Etale.eq_of_mul_unit_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:20:59.326738+00:00
-- url     : https://prove2.me/submissions/d5668ab7-dfb6-4740-a8f4-06d5f648e866

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.eq_of_mul_unit_eq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

namespace WeilConjectures.Etale

/-- Cancellation of a unit -/
theorem _root_.solution {A : Type*} [CommRing A] {a c b u : A} (hu : IsUnit u)
    (ha : a * u = b) (hc : c * u = b) : a = c := by
  exact hu.mul_left_injective (ha.trans hc.symm)

end WeilConjectures.Etale

end
