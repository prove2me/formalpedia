-- Prove2me | Definitions.hex_22.hex_55.Def_Sublemma_Rem_mo_426188
-- name    : Sublemma_Rem_mo_426188
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:45.512524+00:00
-- url     : https://prove2.me/theorems/22551d75-b64b-5488-9c8f-9a97e3da6584
-- title:
--   Helpers for mo:426188
-- statement:
--   Lean definitions for Quadratic patterns in summands of Goldbach's conjecture.
--
--   Source: https://mathoverflow.net/questions/426188
-- source:
--   https://mathoverflow.net/questions/426188

import Mathlib

set_option autoImplicit false

namespace Problem

/-- First summands of ordered prime pairs with sum `n`. -/
def goldbachPrimes (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun p => p.Prime ∧ (n - p).Prime

/-- Sum of the Legendre symbols over the ordered representations of `n`. -/
def quadraticSum (n : ℕ) : ℤ :=
  ∑ p ∈ goldbachPrimes n,
    if h : (n - p).Prime then
      letI : Fact (n - p).Prime := ⟨h⟩
      legendreSym (n - p) (p : ℤ)
    else 0

end Problem


