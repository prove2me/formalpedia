-- Prove2me | Definitions.hex_fd.hex_cc.Def_Sublemma_Rem_oeis_a129833
-- name    : Sublemma_Rem_oeis_a129833
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:33.322559+00:00
-- url     : https://prove2.me/theorems/fdcc5693-2e42-578d-908c-7768d6c64b7c
-- title:
--   Helpers for oeis:a129833
-- statement:
--   Lean definitions for A129833: a(n) = Sum_{k=0..n} binomial(n+1, k+1) * binomial(n, k) * k!.
--
--   Source: https://oeis.org/A129833
-- source:
--   https://oeis.org/A129833

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `a n = ∑_{k=0}^{n} C(n+1, k+1) * C(n, k) * k!`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), Nat.choose (n + 1) (k + 1) * Nat.choose n k * k.factorial

end Problem


