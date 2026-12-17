-- Prove2me | Definitions.hex_8e.hex_19.Def_Sublemma_Rem_oeis_a268622
-- name    : Sublemma_Rem_oeis_a268622
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:20:33.030078+00:00
-- url     : https://prove2.me/theorems/8e19c61a-32e2-5e65-8844-d2f72e257244
-- title:
--   Helpers for oeis:a268622
-- statement:
--   Lean definitions for A268622: Number of n X 2 0..2 arrays with some element plus some horizontally or vertically adjacent neighbor totalli....
--
--   Source: https://oeis.org/A268622
-- source:
--   https://oeis.org/A268622

import Mathlib

set_option autoImplicit false

namespace Problem

open PowerSeries

/-- The number of horizontally or vertically adjacent pairs of the array `x` (with `m + 1` rows)
totalling two. -/
def pairsTotallingTwo (m : ℕ) (x : Fin (m + 1) → Fin 2 → Fin 3) : ℕ :=
  (Finset.univ.filter (fun i : Fin (m + 1) => (x i 0 : ℕ) + (x i 1 : ℕ) = 2)).card +
    (Finset.univ.filter
      (fun p : Fin m × Fin 2 => (x p.1.castSucc p.2 : ℕ) + (x p.1.succ p.2 : ℕ) = 2)).card

/-- A268622: the number of n X 2 arrays over `0..2` with at most one adjacent pair totalling
two. -/
def a : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    (Finset.univ.filter (fun x : Fin (m + 1) → Fin 2 → Fin 3 => pairsTotallingTwo m x ≤ 1)).card

end Problem


