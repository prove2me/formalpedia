-- Prove2me | Definitions.hex_69.hex_17.Def_Sublemma_Rem_mo_103196
-- name    : Sublemma_Rem_mo_103196
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:42.266191+00:00
-- url     : https://prove2.me/theorems/6917daa1-5245-5d52-a696-30639488067d
-- title:
--   Helpers for mo:103196
-- statement:
--   Lean definitions for A pair of binary polynomials whose Hamming weights drop after multiplication by `x + 1`.
--
--   Source: https://mathoverflow.net/questions/103196
-- source:
--   https://mathoverflow.net/questions/103196

import Mathlib

set_option autoImplicit false

namespace Problem

open Polynomial

/-- The Hamming weight of a polynomial: its number of nonzero monomials. -/
def weight (q : (ZMod 2)[X]) : ℕ := q.support.card

/-- `f = x^N + x^3 + x^2 + x + 1` over `F_2`. -/
noncomputable def f (N : ℕ) : (ZMod 2)[X] := X ^ N + X ^ 3 + X ^ 2 + X + 1

/-- `g = x^N + x^4 + x^3 + x^2 + x + 1` over `F_2`. -/
noncomputable def g (N : ℕ) : (ZMod 2)[X] := X ^ N + X ^ 4 + X ^ 3 + X ^ 2 + X + 1

end Problem


