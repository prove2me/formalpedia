-- Prove2me | Definitions.hex_97.hex_e2.Def_Sublemma_Rem_oeis_a391959
-- name    : Sublemma_Rem_oeis_a391959
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:34.302476+00:00
-- url     : https://prove2.me/theorems/97e2e3b7-dc3e-5f0a-8ce6-253fa6cd125e
-- title:
--   Helpers for oeis:a391959
-- statement:
--   Lean definitions for A391959: Second column of A391957 (exponent of 3 in A391956).
--
--   Source: https://oeis.org/A391959
-- source:
--   https://oeis.org/A391959

import Mathlib

set_option autoImplicit false

namespace Problem

/-- A391956(n) by the product formula `Product_{k=1..n} k^(4k - 2n - 1)`. -/
noncomputable def A391956 (n : ℕ) : ℚ :=
  ∏ k ∈ Finset.Icc 1 n, (k : ℚ) ^ (4 * (k : ℤ) - 2 * n - 1)

/-- A391959(n): the exponent of the prime 3 in A391956(n) (offset 0). -/
noncomputable def a (n : ℕ) : ℤ := padicValRat 3 (A391956 n)

/-- A051064(i): the 3-adic valuation of `3 i`. -/
def A051064 (i : ℕ) : ℕ := padicValNat 3 (3 * i)

end Problem


