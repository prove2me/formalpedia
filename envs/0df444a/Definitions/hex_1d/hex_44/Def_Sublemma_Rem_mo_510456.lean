-- Prove2me | Definitions.hex_1d.hex_44.Def_Sublemma_Rem_mo_510456
-- name    : Sublemma_Rem_mo_510456
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:55:10.430794+00:00
-- url     : https://prove2.me/theorems/1d44f8ec-41d6-5e41-a371-9e46243d249d
-- title:
--   Helpers for mo:510456
-- statement:
--   Lean definitions for MathOverflow 510456: the worked example a_{10,2} = 45.
--
--   Source: https://mathoverflow.net/questions/510456
-- source:
--   https://mathoverflow.net/questions/510456

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `FirstAt n m d k`: `k` is the smallest positive integer such that the digit `d` appears in
the base-`n` expansion of `k * m`. This is `s_d = k` in the question. -/
abbrev FirstAt (n m d k : ℕ) : Prop :=
  0 < k ∧ d ∈ Nat.digits n (k * m) ∧ ∀ j ∈ Finset.Ico 1 k, d ∉ Nat.digits n (j * m)

end Problem


