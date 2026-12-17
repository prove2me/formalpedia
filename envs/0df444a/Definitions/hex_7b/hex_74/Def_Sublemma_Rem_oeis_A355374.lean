-- Prove2me | Definitions.hex_7b.hex_74.Def_Sublemma_Rem_oeis_A355374
-- name    : Sublemma_Rem_oeis_A355374
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:57:36.10063+00:00
-- url     : https://prove2.me/theorems/7b74e816-f03d-5fa2-9a2a-f8d1f0cb81d2
-- title:
--   Helpers for oeis:A355374
-- statement:
--   Lean definitions for OEIS A355374: number of proper divisors equals the binary weight of the previous term.
--
--   Source: https://oeis.org/A355374
-- source:
--   https://oeis.org/A355374

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The next term given the previous terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ l ∧ (Nat.properDivisors m).card = (Nat.digits 2 (l.headD 0)).sum}

/-- `terms k = [a(k+1), ..., a(2), a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A355374(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

end Problem


