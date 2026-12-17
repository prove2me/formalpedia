-- Prove2me | Definitions.hex_f8.hex_f4.Def_Sublemma_Rem_mo_293764
-- name    : Sublemma_Rem_mo_293764
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:58.795488+00:00
-- url     : https://prove2.me/theorems/f8f4a4dc-f68a-57d6-9cdf-093f16700799
-- title:
--   Helpers for mo:293764
-- statement:
--   Lean definitions for Convolutions of divisor-power sums in the odd-odd case.
--
--   Source: https://mathoverflow.net/questions/293764
-- source:
--   https://mathoverflow.net/questions/293764

import Mathlib

set_option autoImplicit false

namespace Problem

open ArithmeticFunction

/-- The discrete convolution `sum_{m=1}^{n-1} sigma_k(m) sigma_l(n-m)`. -/
def conv (k l n : ℕ) : ℤ :=
  ∑ m ∈ Finset.Ico 1 n, ((ArithmeticFunction.sigma k m : ℕ) : ℤ) * ((ArithmeticFunction.sigma l (n - m) : ℕ) : ℤ)

end Problem


