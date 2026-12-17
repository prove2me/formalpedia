-- Prove2me | Definitions.hex_74.hex_e5.Def_Sublemma_Rem_oeis_a056243
-- name    : Sublemma_Rem_oeis_a056243
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:26.085229+00:00
-- url     : https://prove2.me/theorems/74e5c676-c65d-55b8-b9bd-4bb696e3475c
-- title:
--   Helpers for oeis:a056243
-- statement:
--   Lean definitions for A056243: Third diagonal of triangle A056242..
--
--   Source: https://oeis.org/A056243
-- source:
--   https://oeis.org/A056243

import Mathlib

set_option autoImplicit false

namespace Problem

open PowerSeries

/-- The triangle of A056242, by its explicit formula. -/
def T (n k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range k,
    (-1) ^ (k - 1 - j) * ((k - 1).choose j : ℤ) * ((n + 2 * j - 1).choose (2 * j) : ℤ)

/-- A056243: the third diagonal T(n, n-2) for n >= 3 (and 0 for n < 3). -/
def a (n : ℕ) : ℤ := if n < 3 then 0 else T n (n - 2)

end Problem


