-- Prove2me | solution 1 for Polynomial.isDomain_and_isIntegrallyClosed_of_base
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:04.052944+00:00
-- url     : https://prove2.me/submissions/b31485dd-1656-413c-848f-c5d23679d5ed

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Polynomial.isDomain_and_isIntegrallyClosed_of_base`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u

/-- $R[t]$ is a normal domain -/
theorem _root_.solution
    (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    IsDomain (Polynomial R) ∧ IsIntegrallyClosed (Polynomial R) := by
  exact ⟨inferInstance, inferInstance⟩

end
