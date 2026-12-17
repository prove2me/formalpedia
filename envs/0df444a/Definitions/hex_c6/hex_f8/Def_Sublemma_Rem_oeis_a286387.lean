-- Prove2me | Definitions.hex_c6.hex_f8.Def_Sublemma_Rem_oeis_a286387
-- name    : Sublemma_Rem_oeis_a286387
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:21:02.910021+00:00
-- url     : https://prove2.me/theorems/c6f8ada6-0479-5065-950e-98f3c1d13065
-- title:
--   Helpers for oeis:a286387
-- statement:
--   Lean definitions for OEIS A286387 (Stern's diatomic sequence at squares) is constant on the classes of A103391.
--
--   Source: https://oeis.org/A286387
-- source:
--   https://oeis.org/A286387

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Stern's diatomic sequence A002487. -/
def stern : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if (n + 2) % 2 = 0 then stern ((n + 2) / 2) else stern ((n + 2) / 2) + stern ((n + 2) / 2 + 1)
decreasing_by all_goals omega

/-- A286387: `a(n) = A002487(n^2)`. -/
def a (n : ℕ) : ℕ := stern (n ^ 2)

/-- A103391 (offset 1): `a(1) = 1`, and `a(n) = ((n-1)/2^v + 3)/2` for `n > 1`, where `v` is the
2-adic valuation of `n - 1`. -/
def A103391 (n : ℕ) : ℕ :=
  if n = 1 then 1 else ((n - 1) / 2 ^ padicValNat 2 (n - 1) + 3) / 2

end Problem


