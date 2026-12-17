-- Prove2me | Definitions.hex_15.hex_69.Def_Sublemma_Rem_mo_456701
-- name    : Sublemma_Rem_mo_456701
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:54:05.570582+00:00
-- url     : https://prove2.me/theorems/1569238c-9c2d-5cc7-be69-260740ebbb69
-- title:
--   Helpers for mo:456701
-- statement:
--   Lean definitions for A ratio of partial Bell polynomials at the squares of odd double factorials.
--
--   Source: https://mathoverflow.net/questions/456701
-- source:
--   https://mathoverflow.net/questions/456701

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `x_i` for `i ≥ 1`: `x_{2j+1} = ((2j-1)!!)²` and `x_{2j} = 0` (the truncated subtraction
`1 - 2 = 0` gives `0!! = 1 = (-1)!!` for `i = 1`). -/
def x (i : ℕ) : ℕ := if i % 2 = 1 then ((i - 2).doubleFactorial) ^ 2 else 0

/-- Fuel-bounded recurrence for the partial Bell polynomial `B_{n,k}` evaluated at the `x_i`. -/
def bellAux (fuel : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun n k => if n = 0 ∧ k = 0 then 1 else 0)
    (fun _ ih n k =>
      if n = 0 then (if k = 0 then 1 else 0)
      else if k = 0 then 0
      else ∑ i ∈ Finset.range n, (n - 1).choose i * x (i + 1) * ih (n - 1 - i) (k - 1)) fuel

/-- The partial Bell polynomial `B_{n,k}(x_1, x_2, ...)` evaluated at the values `x_i` above. -/
def B (n k : ℕ) : ℕ := bellAux (n + 1) n k

/-- Controls: `B_{4,2}(x) = 4 x_1 x_3 + 3 x_2² = 4` and `B_{5,2}(x) = 5 x_1 x_4 + 10 x_2 x_3 = 0`. -/
example : B 4 2 = 4 ∧ B 5 2 = 0 := by decide +kernel

end Problem


