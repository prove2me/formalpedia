-- Prove2me | Definitions.hex_be.hex_bc.Def_Sublemma_Rem_oeis_a026050
-- name    : Sublemma_Rem_oeis_a026050
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:57:41.834492+00:00
-- url     : https://prove2.me/theorems/bebcc984-4f57-580f-a986-80730a748e27
-- title:
--   Helpers for oeis:a026050
-- statement:
--   Lean definitions for A026050: a(n) = (d(n)-r(n))/2, where d = A026049 and r is the periodic sequence with.
--
--   Source: https://oeis.org/A026050
-- source:
--   https://oeis.org/A026050

import Mathlib

set_option autoImplicit false

namespace Problem

open PowerSeries

/-- A026049: `d(n) = (1,2,...,n) . (7,8,...,n,1,2,3,4,5,6)`, for `n ≥ 7`. -/
def d (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (i + 1) * (if i + 7 ≤ n then i + 7 else i + 7 - n)

/-- The periodic sequence with fundamental period `(1,0,0,1)`, starting at `n = 7`. -/
def r (n : ℕ) : ℕ := if (n - 7) % 4 = 0 ∨ (n - 7) % 4 = 3 then 1 else 0

/-- A026050: `a(n) = (d(n) - r(n))/2`, for `n ≥ 7`. -/
def a (n : ℕ) : ℕ := (d n - r n) / 2

/-- The generating function `Sum_{n>=7} a(n) x^n`, with offset 7. -/
noncomputable def A : PowerSeries ℤ := mk fun n => if n < 7 then 0 else (a n : ℤ)

end Problem


