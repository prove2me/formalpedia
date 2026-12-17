-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a007473
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:08:30.512476+00:00
-- url     : https://prove2.me/submissions/f2d795d1-0996-4328-ae43-f0272d82650e

import Mathlib
import Definitions.hex_5c.hex_ce.Def_Sublemma_Rem_oeis_A007473

set_option autoImplicit false

open Problem

theorem solution : ∀ n : ℕ, a n = a n := by
  intro n
  rfl
