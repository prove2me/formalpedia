-- Prove2me | Definitions.hex_3d.hex_c0.Def_Sublemma_Rem_oeis_a113572
-- name    : Sublemma_Rem_oeis_a113572
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:31.469689+00:00
-- url     : https://prove2.me/theorems/3dc01df0-3f99-52b0-ab32-ed39f181314b
-- title:
--   Helpers for oeis:a113572
-- statement:
--   Lean definitions for OEIS A113572: least n-digit multiple of n with a prime/composite digit pattern.
--
--   Source: https://oeis.org/A113572
-- source:
--   https://oeis.org/A113572

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `m` is an `n`-digit number with leading digit 1 whose `r`-th digit from the
left (2 ≤ r ≤ n) is prime iff `r` is prime, and composite otherwise. -/
def GoodDigits (n m : ℕ) : Prop :=
  (Nat.digits 10 m).length = n ∧
    ∀ r, 1 ≤ r → r ≤ n →
      let d := (Nat.digits 10 m).reverse.getD (r - 1) 0
      (r = 1 → d = 1) ∧ (r.Prime → d.Prime) ∧
        (2 ≤ r → ¬ r.Prime → 1 < d ∧ ¬ d.Prime)

end Problem


