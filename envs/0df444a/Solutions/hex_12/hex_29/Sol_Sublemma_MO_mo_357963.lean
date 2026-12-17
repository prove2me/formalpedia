-- Prove2me | solution 1 for Sublemma.MO.mo_357963
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:46:14.078604+00:00
-- url     : https://prove2.me/submissions/a9d97655-54e2-4bfc-b633-8d4653bf3113

import Mathlib
import Definitions.hex_a9.hex_28.Def_Sublemma_Rem_mo_357963

set_option autoImplicit false

open Problem

open Problem in
theorem solution : delta 6 = 4 ∧ delta 4 = 1 ∧ delta 1 = 0 ∧ delta 12 = 17 ∧ delta 17 = 0 ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ 60 → delta n % 4 = (if 4 ∣ n then 1 else 0) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩
  intro n h1 h60
  interval_cases n <;> decide +kernel
