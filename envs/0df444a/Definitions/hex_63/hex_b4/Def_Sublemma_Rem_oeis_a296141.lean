-- Prove2me | Definitions.hex_63.hex_b4.Def_Sublemma_Rem_oeis_a296141
-- name    : Sublemma_Rem_oeis_a296141
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:22:30.341091+00:00
-- url     : https://prove2.me/theorems/63b4913d-4d1e-538e-a62e-f20b5751be2b
-- title:
--   Helpers for oeis:a296141
-- statement:
--   Lean definitions for A296141: Barker's recurrence.
--
--   Source: https://oeis.org/A296141
-- source:
--   https://oeis.org/A296141

import Mathlib

set_option autoImplicit false

namespace Problem

/-- A296141: `a(n) = Sum_{i=1..floor((n-1)/2)} i * ((n-i+1) mod 2)`. -/
def a (n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 ((n - 1) / 2), i * ((n - i + 1) % 2)

end Problem


