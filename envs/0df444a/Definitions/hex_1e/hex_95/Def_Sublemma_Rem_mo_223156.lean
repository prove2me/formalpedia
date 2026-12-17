-- Prove2me | Definitions.hex_1e.hex_95.Def_Sublemma_Rem_mo_223156
-- name    : Sublemma_Rem_mo_223156
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:53.77892+00:00
-- url     : https://prove2.me/theorems/1e959f27-ff88-54c4-a9be-b480a9366b95
-- title:
--   Helpers for mo:223156
-- statement:
--   Lean definitions for Mixed sums of three k-th powers.
--
--   Source: https://mathoverflow.net/questions/223156
-- source:
--   https://mathoverflow.net/questions/223156

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `S k = {±x^k ± y^k ± z^k}` with independent signs. -/
def S (k : ℕ) : Set ℤ :=
  {n | ∃ x y z a b c : ℤ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ (c = 1 ∨ c = -1) ∧
    n = a * x ^ k + b * y ^ k + c * z ^ k}

/-- Every element of `S k` has residue mod `M` outside the list `bad`. -/
def Avoids (k M : ℕ) (bad : List ℤ) : Prop := ∀ n ∈ S k, n % (M : ℤ) ∉ bad

end Problem


