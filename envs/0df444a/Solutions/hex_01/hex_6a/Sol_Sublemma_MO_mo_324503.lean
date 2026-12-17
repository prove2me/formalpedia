-- Prove2me | solution 1 for Sublemma.MO.mo_324503
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:45:39.22148+00:00
-- url     : https://prove2.me/submissions/797de6de-b37c-44c2-a76e-b57aa19a1e4b

import Mathlib
import Definitions.hex_d1.hex_00.Def_Sublemma_Rem_mo_324503

set_option autoImplicit false

open Problem

open Problem in
theorem solution : ∀ n : ℕ, 1 ≤ n → n ≤ 6 → SPP n = TSPP n * TSSCPP2 n := by
  intro n h1 h6
  interval_cases n <;> decide +kernel
