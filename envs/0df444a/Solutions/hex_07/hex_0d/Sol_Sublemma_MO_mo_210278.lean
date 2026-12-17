-- Prove2me | solution 1 for Sublemma.MO.mo_210278
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:59:03.271297+00:00
-- url     : https://prove2.me/submissions/374a0285-0c2c-4c71-8a35-60b82879d0f7

import Mathlib

set_option autoImplicit false

theorem solution : (Finset.univ.filter fun p : Fin 7 × Fin 39 =>
    2*((p.2.val : ℤ)-19)^2 = ((p.1.val : ℤ)-3)^6 - ((p.1.val : ℤ)-3)^2 + 2).card = 10 := by
  decide
