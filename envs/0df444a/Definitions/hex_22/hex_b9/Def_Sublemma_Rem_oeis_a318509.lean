-- Prove2me | Definitions.hex_22.hex_b9.Def_Sublemma_Rem_oeis_a318509
-- name    : Sublemma_Rem_oeis_a318509
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:23:13.609567+00:00
-- url     : https://prove2.me/theorems/22b90118-e029-5ccd-945a-0df509827e40
-- title:
--   Helpers for oeis:a318509
-- statement:
--   Lean definitions for OEIS A318509: the 2-adic valuation of the completely multiplicative Stern sequence.
--
--   Source: https://oeis.org/A318509
-- source:
--   https://oeis.org/A318509

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Stern's diatomic sequence A002487. -/
def stern : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (n + 2) =>
    if (n + 2) % 2 = 0 then stern ((n + 2) / 2)
    else stern ((n + 2) / 2) + stern ((n + 2) / 2 + 1)
decreasing_by all_goals omega

/-- A318509: completely multiplicative with `a(p) = stern(p)`. -/
def a (n : ℕ) : ℕ := (n.primeFactorsList.map stern).prod

end Problem


