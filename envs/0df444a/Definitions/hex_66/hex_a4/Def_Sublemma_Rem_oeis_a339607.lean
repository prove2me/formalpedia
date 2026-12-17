-- Prove2me | Definitions.hex_66.hex_a4.Def_Sublemma_Rem_oeis_a339607
-- name    : Sublemma_Rem_oeis_a339607
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:23:51.711482+00:00
-- url     : https://prove2.me/theorems/66a407fb-5ab2-5283-94a5-461eef95823e
-- title:
--   Helpers for oeis:a339607
-- statement:
--   Lean definitions for OEIS A339607: least unused number containing the binary weight of the previous term.
--
--   Source: https://oeis.org/A339607
-- source:
--   https://oeis.org/A339607

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The binary weight (number of 1 bits) of `k`. -/
def wt (k : ℕ) : ℕ := (Nat.digits 2 k).sum

/-- The next term after the list `L` of previous terms: the least `m > 0` not in `L` whose binary
expansion contains the binary expansion of the weight of the last term of `L`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.digits 2 (wt (L.getLastD 0)) <:+: Nat.digits 2 m}

/-- `terms n = [a(1), ..., a(n+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => terms n ++ [next (terms n)]

/-- A339607(n), for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getLastD 0

end Problem


