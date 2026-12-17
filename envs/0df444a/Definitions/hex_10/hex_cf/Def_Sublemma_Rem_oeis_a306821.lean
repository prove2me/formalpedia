-- Prove2me | Definitions.hex_10.hex_cf.Def_Sublemma_Rem_oeis_a306821
-- name    : Sublemma_Rem_oeis_a306821
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:23:10.206313+00:00
-- url     : https://prove2.me/theorems/10cf5241-abfa-50e9-ab4b-0a3ea1b40bb5
-- title:
--   Helpers for oeis:a306821
-- statement:
--   Lean definitions for A306821: denominators of the inverse binomial transform of the swapped original Bernoulli numbers.
--
--   Source: https://oeis.org/A306821
-- source:
--   https://oeis.org/A306821

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The original Bernoulli numbers (`B_1 = +1/2`, Mathlib's `bernoulli'`) with the first two terms
`1` and `1/2` swapped. -/
def b (k : ℕ) : ℚ := if k = 0 then 1 / 2 else if k = 1 then 1 else bernoulli' k

/-- The inverse binomial transform of `b`. -/
def t (n : ℕ) : ℚ := ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * b k

/-- A306821: the denominators of `t`. -/
def A306821 (n : ℕ) : ℕ := (t n).den

/-- A001897: denominators of the cosecant numbers `-2*(2^(2*n-1)-1)*Bernoulli(2*n)`. -/
def A001897 (n : ℕ) : ℕ := (-2 * ((2 : ℚ) ^ ((2 * n : ℤ) - 1) - 1) * bernoulli (2 * n)).den

end Problem


