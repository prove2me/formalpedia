-- Prove2me | Definitions.hex_f6.hex_32.Def_Sublemma_Rem_mo_70307
-- name    : Sublemma_Rem_mo_70307
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:55:18.333289+00:00
-- url     : https://prove2.me/theorems/f632172b-d3dd-516c-b74c-b655415e0dc0
-- title:
--   Helpers for mo:70307
-- statement:
--   Lean definitions for Jacobsthal function and its variant restricted to squares.
--
--   Source: https://mathoverflow.net/questions/70307
-- source:
--   https://mathoverflow.net/questions/70307

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The Jacobsthal function. -/
noncomputable def jac (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∀ a : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (a + i) n}

/-- The variant restricted to starting points that are squares. -/
noncomputable def jacSq (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∀ s : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (s ^ 2 + i) n}

end Problem


