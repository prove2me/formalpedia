-- Prove2me | Definitions.hex_ad.hex_1d.Def_Sublemma_Rem_oeis_a026488
-- name    : Sublemma_Rem_oeis_a026488
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:58:05.397969+00:00
-- url     : https://prove2.me/theorems/ad1d7af2-9d52-5186-b033-eb4b6ce09c17
-- title:
--   Helpers for oeis:a026488
-- statement:
--   Lean definitions for A026488: Least positive integer > a(n-1) not of the form a(i)*a(j) - a(k).
--
--   Source: https://oeis.org/A026488
-- source:
--   https://oeis.org/A026488

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Characterization of A026488 on indices n >= 1. -/
def IsA026488 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧
  ∀ n : ℕ, 1 ≤ n →
    a (n + 1) = sInf {x : ℕ | a n < x ∧
      ∀ i j k : ℕ, 1 ≤ i → i ≤ j → j ≤ k → k ≤ n + 1 →
        let v : ℕ → ℕ := fun m => if m = n + 1 then x else a m
        (v i * v j : ℤ) - (v k : ℤ) ≠ (x : ℤ)}

end Problem


