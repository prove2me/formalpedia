-- Prove2me | Definitions.hex_2c.hex_82.Def_Sublemma_Rem_oeis_a127363
-- name    : Sublemma_Rem_oeis_a127363
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:32.972893+00:00
-- url     : https://prove2.me/theorems/2c828ad6-a876-510f-8fca-19f1fde8d476
-- title:
--   Helpers for oeis:a127363
-- statement:
--   Lean definitions for A127363: a(n) = Sum_{k=0..n} C(n, floor(k/2)) * (-4)^(n-k).
--
--   Source: https://oeis.org/A127363
-- source:
--   https://oeis.org/A127363

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `a n`: the sum `∑_{k=0}^{n} C(n, ⌊k/2⌋) * (-4)^{n-k}` over `ℤ`. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose n (k / 2) : ℤ) * (-4 : ℤ) ^ (n - k)

end Problem


