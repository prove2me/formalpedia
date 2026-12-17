-- Prove2me | Definitions.hex_1b.hex_b6.Def_Sublemma_Rem_oeis_a064414
-- name    : Sublemma_Rem_oeis_a064414
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:44.179182+00:00
-- url     : https://prove2.me/theorems/1bb6000a-0d91-5a7a-963b-b1ef41509a92
-- title:
--   Helpers for oeis:a064414
-- statement:
--   Lean definitions for OEIS A064414: numbers that divide at least one term in every Fibonacci sequence.
--
--   Source: https://oeis.org/A064414
-- source:
--   https://oeis.org/A064414

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The generalized Fibonacci sequence with `G₁ = a`, `G₂ = b` (index shifted: `G (k+1)`). -/
def G (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | k + 2 => G a b k + G a b (k + 1)

/-- A001177: the least `k ≥ 1` with `d ∣ F_k`. -/
noncomputable def alpha (d : ℕ) : ℕ := sInf {k | 0 < k ∧ d ∣ Nat.fib k}

end Problem


