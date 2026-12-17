-- Prove2me | Definitions.hex_b9.hex_8b.Def_Sublemma_Rem_oeis_a256852
-- name    : Sublemma_Rem_oeis_a256852
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:18:51.005326+00:00
-- url     : https://prove2.me/theorems/b98bd390-b955-55c6-ac0f-db0445130d01
-- title:
--   Helpers for oeis:a256852
-- statement:
--   Lean definitions for A256852: Number of ways to write prime(n) = a^2 + b^4..
--
--   Source: https://oeis.org/A256852
-- source:
--   https://oeis.org/A256852

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The number of pairs of positive integers `(a, b)` with `a ^ 2 + b ^ 4 = p`. -/
def count (p : ℕ) : ℕ :=
  ((Finset.Icc 1 p ×ˢ Finset.Icc 1 p).filter (fun ab => ab.1 ^ 2 + ab.2 ^ 4 = p)).card

/-- A256852: the number of ways to write the `n`-th prime as `a ^ 2 + b ^ 4`. -/
noncomputable def a (n : ℕ) : ℕ := count (Nat.nth Nat.Prime (n - 1))

end Problem


