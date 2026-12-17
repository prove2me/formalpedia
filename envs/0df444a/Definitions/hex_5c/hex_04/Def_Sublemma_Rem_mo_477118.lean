-- Prove2me | Definitions.hex_5c.hex_04.Def_Sublemma_Rem_mo_477118
-- name    : Sublemma_Rem_mo_477118
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:54:53.404814+00:00
-- url     : https://prove2.me/theorems/5c04045c-251f-5d4d-b573-50c87fcaab00
-- title:
--   Helpers for mo:477118
-- statement:
--   Lean definitions for Two notions of power-associativity for loops.
--
--   Source: https://mathoverflow.net/questions/477118
-- source:
--   https://mathoverflow.net/questions/477118

import Mathlib

set_option autoImplicit false

namespace Problem

/-- A loop: `1` is a two-sided identity and left and right division are uniquely
possible. -/
def IsLoop (L : Type) [Mul L] [One L] : Prop :=
  (∀ a : L, 1 * a = a) ∧ (∀ a : L, a * 1 = a) ∧
  (∀ a b : L, ∃! x : L, a * x = b) ∧ (∀ a b : L, ∃! y : L, y * a = b)

/-- Power-associativity in the magma sense: positive powers only. -/
def MagmaPowAssoc (L : Type) [Mul L] : Prop :=
  ∀ x : L, ∃ p : ℕ → L, p 1 = x ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → p m * p n = p (m + n)

/-- Power-associativity in the loop sense: powers indexed by all integers. -/
def LoopPowAssoc (L : Type) [Mul L] : Prop :=
  ∀ x : L, ∃ p : ℤ → L, p 1 = x ∧ ∀ m n : ℤ, p m * p n = p (m + n)

/-- Every element has a unique two-sided inverse. -/
def HasTwoSidedInverses (L : Type) [Mul L] [One L] : Prop :=
  ∀ x : L, ∃! y : L, x * y = 1 ∧ y * x = 1

end Problem


