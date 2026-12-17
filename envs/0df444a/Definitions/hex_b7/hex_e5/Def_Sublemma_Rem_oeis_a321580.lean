-- Prove2me | Definitions.hex_b7.hex_e5.Def_Sublemma_Rem_oeis_a321580
-- name    : Sublemma_Rem_oeis_a321580
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:23:30.299567+00:00
-- url     : https://prove2.me/theorems/b7e5a96a-c180-53a3-953c-9e6176e6d4ac
-- title:
--   Helpers for oeis:a321580
-- statement:
--   Lean definitions for A321580: Numbers k such that it is possible to reverse a deck of k cards by a sequence of.
--
--   Source: https://oeis.org/A321580
-- source:
--   https://oeis.org/A321580

import Mathlib

set_option autoImplicit false

namespace Problem

/-- One perfect Faro shuffle with cut of a deck of k cards. -/
def shuffle (k : ℕ) (d : ℕ → ℕ) : ℕ → ℕ :=
  fun i => if i < k / 2 then d (2 * i + 1) else d (2 * (i - k / 2))

/-- k is a term of A321580. -/
def InSeq (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ j : ℕ, 1 ≤ j ∧ ∀ i < k, (shuffle k)^[j] (fun i => i + 1) i = k - i

/-- A321580(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth InSeq (n - 1)

/-- m divides 2^k + 1 for some nonnegative k. -/
def DividesTwoPowAddOne (m : ℕ) : Prop := ∃ k : ℕ, m ∣ 2 ^ k + 1

/-- A014657(n), offset 1. -/
noncomputable def A014657 (n : ℕ) : ℕ := Nat.nth DividesTwoPowAddOne (n - 1)

end Problem


