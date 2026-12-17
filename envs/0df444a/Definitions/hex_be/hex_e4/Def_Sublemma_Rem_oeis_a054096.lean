-- Prove2me | Definitions.hex_be.hex_e4.Def_Sublemma_Rem_oeis_a054096
-- name    : Sublemma_Rem_oeis_a054096
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:57:56.13691+00:00
-- url     : https://prove2.me/theorems/bee4d84a-4d40-5f69-af6a-e2e42f237916
-- title:
--   Helpers for oeis:a054096
-- statement:
--   Lean definitions for A054096: T(n,2), array T as in A054090..
--
--   Source: https://oeis.org/A054096
-- source:
--   https://oeis.org/A054096

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The array A054090; r(h) is written out as Sum_{j=0..h} T(h,j). -/
def T : ℕ → ℕ → ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 1 => ∑ j ∈ Finset.range (n + 1), T n j
  | n + 1, k + 2 =>
    if k + 2 ≤ n + 1 then
      T (n + 1) (k + 1) -
        (-1) ^ (k + 2) * ∑ j ∈ Finset.range (n + 1 - (k + 2) + 1), T (n + 1 - (k + 2)) j
    else 0

/-- A054096(n) = T(n,2), n >= 2. -/
def a (n : ℕ) : ℤ := T n 2

/-- A006183 at its offset 1: a(1) = 1, a(2) = 2, a(n) = n*a(n-1) + (3-n)*a(n-2) for n >= 3. -/
def A006183 : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n + 3 => ((n : ℤ) + 3) * A006183 (n + 2) + (3 - ((n : ℤ) + 3)) * A006183 (n + 1)

end Problem


