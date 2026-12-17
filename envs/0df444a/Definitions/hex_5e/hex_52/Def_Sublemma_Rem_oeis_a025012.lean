-- Prove2me | Definitions.hex_5e.hex_52.Def_Sublemma_Rem_oeis_a025012
-- name    : Sublemma_Rem_oeis_a025012
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:57:41.535479+00:00
-- url     : https://prove2.me/theorems/5e529316-756b-5192-9b66-809d28325d73
-- title:
--   Helpers for oeis:a025012
-- statement:
--   Lean definitions for OEIS A025012: Central heptanomial coefficients.
--
--   Source: https://oeis.org/A025012
-- source:
--   https://oeis.org/A025012

import Mathlib

set_option autoImplicit false

namespace Problem

/-- A025012(n): the largest coefficient of `(1 + x + ... + x^6)^n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.range (6 * n + 1)).sup fun k =>
    ((∑ i ∈ Finset.range 7, (Polynomial.X : Polynomial ℕ) ^ i) ^ n).coeff k

end Problem


