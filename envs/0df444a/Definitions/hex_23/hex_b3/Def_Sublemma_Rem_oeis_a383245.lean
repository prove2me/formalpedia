-- Prove2me | Definitions.hex_23.hex_b3.Def_Sublemma_Rem_oeis_a383245
-- name    : Sublemma_Rem_oeis_a383245
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:24:53.11813+00:00
-- url     : https://prove2.me/theorems/23b375e2-c248-5bd3-b1da-1661839d181e
-- title:
--   Helpers for oeis:a383245
-- statement:
--   Lean definitions for OEIS A383245.
--
--   Source: https://oeis.org/A383245
-- source:
--   https://oeis.org/A383245

import Mathlib

set_option autoImplicit false

namespace Problem

def digitStep (d e : ℕ) : Prop := d % 2 = 0 → e < d

def admissible (n : ℕ) : Prop :=
  0 < n ∧ 0 ∉ Nat.digits 10 n ∧
    ((Nat.digits 10 n).reverse).IsChain digitStep

def firstDigit (n : ℕ) : ℕ := (Nat.digits 10 n).reverse.headD 0

def lastDigit (n : ℕ) : ℕ := (Nat.digits 10 n).headD 0

def follows (n m : ℕ) : Prop := digitStep (lastDigit n) (firstDigit m)

noncomputable def next (used : Finset ℕ) (previous : ℕ) : ℕ :=
  sInf {m : ℕ | admissible m ∧ m ∉ used ∧ follows previous m}

noncomputable def state : ℕ → Finset ℕ × ℕ
  | 0 => (∅, 1)
  | n + 1 =>
    let m := next (state n).1 (state n).2
    (insert m (state n).1, m)

/-- A342043, zero-based: `a n` is source term `n + 1`. -/
noncomputable def a (n : ℕ) : ℕ := next (state n).1 (state n).2

/-- The defining property of A383245 (zero, whose decimal representation is the digit 0,
is listed explicitly). -/
def inEntry (m : ℕ) : Prop :=
  m = 0 ∨ 0 ∈ Nat.digits 10 m ∨
    ∃ d e : ℕ, [d, e] <:+: (Nat.digits 10 m).reverse ∧ d % 2 = 0 ∧ d ≤ e

end Problem


