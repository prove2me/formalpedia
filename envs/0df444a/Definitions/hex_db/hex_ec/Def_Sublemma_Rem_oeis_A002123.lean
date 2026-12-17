-- Prove2me | Definitions.hex_db.hex_ec.Def_Sublemma_Rem_oeis_A002123
-- name    : Sublemma_Rem_oeis_A002123
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:56:46.512912+00:00
-- url     : https://prove2.me/theorems/dbecd51a-4329-5f53-ba11-fdc0f8f858cd
-- title:
--   Helpers for oeis:A002123
-- statement:
--   Lean definitions for OEIS A002123.
--
--   Source: https://oeis.org/A002123
-- source:
--   https://oeis.org/A002123

import Mathlib

set_option autoImplicit false

namespace Problem

def IsA002123 (a : ℕ → ℤ) : Prop :=
  a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧
    ∀ n : ℕ, 2 < n →
      a n +
          (∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), a (n - q)) =
        if Nat.Prime n then n else 0

end Problem


