-- Prove2me | Definitions.hex_89.hex_15.Def_Sublemma_Rem_mo_43774
-- name    : Sublemma_Rem_mo_43774
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:55.726107+00:00
-- url     : https://prove2.me/theorems/89159b6d-a58e-5f5b-98f0-1411d0a16f18
-- title:
--   Helpers for mo:43774
-- statement:
--   Lean definitions for Representations of n by 2x^2 + y^2 + z^2 with x, y, z all integers or all half-integers.
--
--   Source: https://mathoverflow.net/questions/43774
-- source:
--   https://mathoverflow.net/questions/43774

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Number of integer triples `(x, y, z)` with `2x^2 + y^2 + z^2 = n`; the coordinates are
`i - s` for `i` in `range (2s+1)` with `s = Nat.sqrt n`, i.e. the box `|x|, |y|, |z| <= sqrt n`. -/
def rInt (n : ℕ) : ℕ :=
  ((Finset.range (2 * Nat.sqrt n + 1) ×ˢ Finset.range (2 * Nat.sqrt n + 1) ×ˢ Finset.range (2 * Nat.sqrt n + 1)).filter
    (fun t => 2 * ((t.1 : ℤ) - Nat.sqrt n) ^ 2 + ((t.2.1 : ℤ) - Nat.sqrt n) ^ 2 + ((t.2.2 : ℤ) - Nat.sqrt n) ^ 2
      = (n : ℤ))).card

/-- Number of half-integer triples `(a/2, b/2, c/2)`, `a, b, c` odd, with
`2 (a/2)^2 + (b/2)^2 + (c/2)^2 = n`, i.e. `2a^2 + b^2 + c^2 = 4n`; the coordinates `a, b, c`
are `i - s` for `i` in `range (2s+1)` with `s = Nat.sqrt (4n)`, i.e. the box `|a|, |b|, |c| <= sqrt (4n)`. -/
def rHalf (n : ℕ) : ℕ :=
  ((Finset.range (2 * Nat.sqrt (4 * n) + 1) ×ˢ Finset.range (2 * Nat.sqrt (4 * n) + 1) ×ˢ Finset.range (2 * Nat.sqrt (4 * n) + 1)).filter
    (fun t => ((t.1 : ℤ) - Nat.sqrt (4 * n)) % 2 = 1 ∧ ((t.2.1 : ℤ) - Nat.sqrt (4 * n)) % 2 = 1 ∧
      ((t.2.2 : ℤ) - Nat.sqrt (4 * n)) % 2 = 1 ∧
      2 * ((t.1 : ℤ) - Nat.sqrt (4 * n)) ^ 2 + ((t.2.1 : ℤ) - Nat.sqrt (4 * n)) ^ 2 + ((t.2.2 : ℤ) - Nat.sqrt (4 * n)) ^ 2
        = 4 * (n : ℤ))).card

/-- Total number of representations (all coordinates integers or all half-integers). -/
def r (n : ℕ) : ℕ := rInt n + rHalf n

end Problem


