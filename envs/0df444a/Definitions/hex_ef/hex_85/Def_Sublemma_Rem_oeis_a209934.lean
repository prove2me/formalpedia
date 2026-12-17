-- Prove2me | Definitions.hex_ef.hex_85.Def_Sublemma_Rem_oeis_a209934
-- name    : Sublemma_Rem_oeis_a209934
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:44.870477+00:00
-- url     : https://prove2.me/theorems/ef856093-1c83-5f20-8695-30772ec5da06
-- title:
--   Helpers for oeis:a209934
-- statement:
--   Lean definitions for A209934: first value to occur consecutively in the sequence b_n.
--
--   Source: https://oeis.org/A209934
-- source:
--   https://oeis.org/A209934

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The n-th k-almost prime (n ≥ 1). -/
noncomputable def p (k n : ℕ) : ℕ := Nat.nth (fun m => m.primeFactorsList.length = k) (n - 1)

/-- b_n(k): the index of `p k n ^ 2` among the 2k-almost primes. -/
noncomputable def b (n k : ℕ) : ℕ :=
  Nat.count (fun m => m.primeFactorsList.length = 2 * k) (p k n ^ 2) + 1

end Problem


