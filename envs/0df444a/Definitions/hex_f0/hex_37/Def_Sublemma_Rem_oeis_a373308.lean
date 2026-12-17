-- Prove2me | Definitions.hex_f0.hex_37.Def_Sublemma_Rem_oeis_a373308
-- name    : Sublemma_Rem_oeis_a373308
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:24:33.910022+00:00
-- url     : https://prove2.me/theorems/f037541e-e68a-5845-9f0b-d5fd411c2e8e
-- title:
--   Helpers for oeis:a373308
-- statement:
--   Lean definitions for The cube of the signed Thue–Morse generating function.
--
--   Source: https://oeis.org/A373308 (Paul D. Hanna, OEIS Foundation, CC BY-SA 4.0).
-- source:
--   https://oeis.org/A373308 (Paul D. Hanna, OEIS Foundation, CC BY-SA 4.0).

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Int.ModEq

set_option autoImplicit false

namespace Problem

open Polynomial

noncomputable def truncation (d : ℕ) : Polynomial ℤ := ∏ j ∈ Finset.range d, (1-X^(2^j))^3

noncomputable def a (n : ℕ) : ℤ := (truncation (n+1)).coeff n

def thue (n : ℕ) : ℤ := (-1)^((Nat.digits 2 n).sum)

def zeroIndex (m : ℕ) : Prop := ∃ b : ℕ, m=3*b ∧ ∀ t ∈ Nat.digits 4 b, t ≤ 1

end Problem


