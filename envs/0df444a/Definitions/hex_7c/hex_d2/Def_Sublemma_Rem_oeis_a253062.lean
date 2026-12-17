-- Prove2me | Definitions.hex_7c.hex_d2.Def_Sublemma_Rem_oeis_a253062
-- name    : Sublemma_Rem_oeis_a253062
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:18:46.187751+00:00
-- url     : https://prove2.me/theorems/7cd256a7-c57b-57ba-a3d6-2b22a27cdad2
-- title:
--   Helpers for oeis:a253062
-- statement:
--   Lean definitions for A253062: Barker's recurrence and generating function.
--
--   Source: https://oeis.org/A253062
-- source:
--   https://oeis.org/A253062

import Mathlib

set_option autoImplicit false

namespace Problem

/-- f(k, i) of the Maple program of the entry. -/
def f (k i : ℕ) : ℕ :=
  if i = 1 then (23 * 3 ^ k - 1) / 2 else if i = 2 then (33 * 3 ^ k - 1) / 2 else (47 * 3 ^ k - 1) / 2

/-- g(n) of the Maple program: s = n mod 3, replaced by 3 when it is 0, r = (n - s)/3, g(n) = f(r - 2, s). -/
def g (n : ℕ) : ℕ :=
  f ((n - (if n % 3 = 0 then 3 else n % 3)) / 3 - 2) (if n % 3 = 0 then 3 else n % 3)

/-- A253062 by the Maple program of the entry (a(0) = 0 is a convention). -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 5
  | 6 => 7
  | 7 => 11
  | 8 => 16
  | 9 => 23
  | n + 10 => g (n + 10)

end Problem


