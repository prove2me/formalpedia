-- Prove2me | Definitions.hex_f5.hex_ca.Def_Sublemma_Rem_oeis_a069623
-- name    : Sublemma_Rem_oeis_a069623
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:20.026832+00:00
-- url     : https://prove2.me/theorems/f5cabad8-ec39-5595-b39d-2467eed65acb
-- title:
--   Helpers for oeis:a069623
-- statement:
--   Lean definitions for A069623: Number of perfect powers <= n..
--
--   Source: https://oeis.org/A069623
-- source:
--   https://oeis.org/A069623

import Mathlib

set_option autoImplicit false

namespace Problem

open Filter Asymptotics

/-- `m` is a perfect power (A001597): `m = b ^ k` for some `b` and some `k >= 2`. -/
def IsPerfectPower (m : ℕ) : Prop := ∃ b k : ℕ, 2 ≤ k ∧ b ^ k = m

open Classical in
/-- A069623: the number of perfect powers in `[1, n]`. -/
noncomputable def a (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter IsPerfectPower).card

end Problem


