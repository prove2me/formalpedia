-- Prove2me | Definitions.hex_71.hex_89.Def_Sublemma_Rem_oeis_A229075
-- name    : Sublemma_Rem_oeis_A229075
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:57:06.841844+00:00
-- url     : https://prove2.me/theorems/71896f6b-ea18-5d08-94fe-cdba08efc566
-- title:
--   Helpers for oeis:A229075
-- statement:
--   Lean definitions for A229075: the constant `21` in `p^2 + q^2 + c`.
--
--   Source: https://oeis.org/A229075
-- source:
--   https://oeis.org/A229075

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Number of `p` among the first 5000 primes (with `q` the next prime) such that
`p^2 + q^2 + c` is prime. -/
noncomputable def count (c : ℕ) : ℕ :=
  ((Finset.range 5000).filter fun i =>
    (Nat.nth Nat.Prime i ^ 2 + Nat.nth Nat.Prime (i + 1) ^ 2 + c).Prime).card

end Problem


