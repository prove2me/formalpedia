-- Prove2me | Definitions.hex_d9.hex_67.Def_Sublemma_Rem_oeis_a154138
-- name    : Sublemma_Rem_oeis_a154138
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:51.68352+00:00
-- url     : https://prove2.me/theorems/d967cd5f-5c40-5699-a6ea-dbe5f4236c64
-- title:
--   Helpers for oeis:a154138
-- statement:
--   Lean definitions for OEIS A154138: the conjectured recurrence and g.f. for the k with 3 + k(k+1)/2 a square.
--
--   Source: https://oeis.org/A154138 (OEIS Foundation, CC BY-SA 4.0).
-- source:
--   https://oeis.org/A154138 (OEIS Foundation, CC BY-SA 4.0).

import Mathlib

set_option autoImplicit false

namespace Problem

open PowerSeries

/-- 3 plus the k-th triangular number k(k+1)/2 is a perfect square. -/
def P (k : ℕ) : Prop := ∃ m : ℕ, 3 + k * (k + 1) / 2 = m ^ 2

/-- A154138(n), n >= 1: the n-th k (in increasing order) with 3 + k(k+1)/2 a perfect square. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

end Problem


