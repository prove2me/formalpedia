-- Prove2me | Definitions.hex_1e.hex_2b.Def_Sublemma_Rem_mo_311345
-- name    : Sublemma_Rem_mo_311345
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:59.721671+00:00
-- url     : https://prove2.me/theorems/1e2bb365-fe00-5269-b2da-7d05c6758f7c
-- title:
--   Helpers for mo:311345
-- statement:
--   Lean definitions for The polynomial basis 1, x, x^2+2, x^3+3x, x^4+4x^2+6, ....
--
--   Source: https://mathoverflow.net/questions/311345
-- source:
--   https://mathoverflow.net/questions/311345

import Mathlib

set_option autoImplicit false

namespace Problem

open Polynomial in
/-- The `n`-th polynomial: `∑_{j ≤ n/2} C(n,j) X^(n-2j)`. -/
noncomputable def P (n : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (n / 2 + 1), Polynomial.C (n.choose j : ℤ) * Polynomial.X ^ (n - 2 * j)

end Problem


