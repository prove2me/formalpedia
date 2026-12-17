-- Prove2me | Definitions.hex_7e.hex_38.Def_Sublemma_Rem_oeis_a392136
-- name    : Sublemma_Rem_oeis_a392136
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:51.377389+00:00
-- url     : https://prove2.me/theorems/7e38b5bf-6840-56d7-a653-3d956fbff919
-- title:
--   Helpers for oeis:a392136
-- statement:
--   Lean definitions for OEIS A392136: Fourth column of A391957.
--
--   Source: https://oeis.org/A392136
-- source:
--   https://oeis.org/A392136

import Mathlib

set_option autoImplicit false

namespace Problem

/-- A391956(n) = Product_{k=1..n} k^(4k-2n-1). -/
noncomputable def A391956 (n : ℕ) : ℚ :=
  ∏ k ∈ Finset.Icc 1 n, (k : ℚ) ^ (4 * (k : ℤ) - 2 * (n : ℤ) - 1)

/-- A392136(n): exponent of 7 in A391956(n). -/
noncomputable def a (n : ℕ) : ℤ := padicValRat 7 (A391956 n)

/-- A373217(n) = 1 + 7-adic valuation of n. -/
def A373217 (n : ℕ) : ℕ := padicValNat 7 n + 1

end Problem


