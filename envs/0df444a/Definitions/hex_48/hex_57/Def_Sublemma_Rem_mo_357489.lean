-- Prove2me | Definitions.hex_48.hex_57.Def_Sublemma_Rem_mo_357489
-- name    : Sublemma_Rem_mo_357489
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:06.880975+00:00
-- url     : https://prove2.me/theorems/4857478f-1cc0-560d-b3d5-2bbdd7273d1e
-- title:
--   Helpers for mo:357489
-- statement:
--   Lean definitions for Are most semigroups nilpotent of degree 3?.
--
--   Source: https://mathoverflow.net/questions/357489
-- source:
--   https://mathoverflow.net/questions/357489

import Mathlib

set_option autoImplicit false

namespace Problem

open Filter Topology

/-- Associativity of an operation on `Fin n`. -/
def Assoc {n : ℕ} (m : Fin n → Fin n → Fin n) : Prop := ∀ a b c, m (m a b) c = m a (m b c)

/-- Nilpotency of degree `3`. -/
def Nil3 {n : ℕ} (m : Fin n → Fin n → Fin n) : Prop := Assoc m ∧ ∃ z, ∀ a b c, m (m a b) c = z

/-- The number of isomorphism classes of operations on `Fin n` with property `P`. -/
noncomputable def classes (n : ℕ) (P : (Fin n → Fin n → Fin n) → Prop) : ℕ :=
  Nat.card (Quot fun m₁ m₂ : {m // P m} =>
    ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (m₁.1 a b) = m₂.1 (σ a) (σ b))

end Problem


