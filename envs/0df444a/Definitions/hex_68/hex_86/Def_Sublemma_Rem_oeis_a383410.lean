-- Prove2me | Definitions.hex_68.hex_86.Def_Sublemma_Rem_oeis_a383410
-- name    : Sublemma_Rem_oeis_a383410
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:25:15.717486+00:00
-- url     : https://prove2.me/theorems/6886c76c-70cf-576d-9ebd-beacb8d4d809
-- title:
--   Helpers for oeis:a383410
-- statement:
--   Lean definitions for A383410: Array read by downward antidiagonals: A(n,k) = Sum_{i=0..n-1} Sum_{j=0..k+1} binomial(n-1,i)*binomial(k+1,j)....
--
--   Source: https://oeis.org/A383410
-- source:
--   https://oeis.org/A383410

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The array A383410: `A 0 k = 1` and
`A n k = ∑ i ∈ {0, ..., n-1}, ∑ j ∈ {0, ..., k+1}, C(n-1, i) * C(k+1, j) * A i j` for `n ≥ 1`. -/
def A : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k => ∑ i : Fin (n + 1), ∑ j ∈ Finset.range (k + 2),
      n.choose i.val * (k + 1).choose j * A i.val j

/-- A005649: the coefficients of the exponential generating function `1 / (2 - e^x)^2`, that is,
`a n = n! * [x^n] (2 - exp x)⁻¹ ^ 2`, computed in the ring of formal power series over `ℚ`. -/
noncomputable def a (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (((2 : PowerSeries ℚ) - PowerSeries.exp ℚ)⁻¹ ^ 2)

end Problem


