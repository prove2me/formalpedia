-- Prove2me | Definitions.hex_8c.hex_67.Def_Sublemma_Rem_oeis_a079243
-- name    : Sublemma_Rem_oeis_a079243
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:26.069503+00:00
-- url     : https://prove2.me/theorems/8c67b2e1-07f7-5f60-a775-781d0bcf4173
-- title:
--   Helpers for oeis:a079243
-- statement:
--   Lean definitions for OEIS A079243.
--
--   Source: https://oeis.org/A079243
-- source:
--   https://oeis.org/A079243

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `(x*y)*z = x*(y*z)` for all `x, y, z`. -/
def IsAssoc {n : ℕ} (op : Fin n → Fin n → Fin n) : Prop :=
  ∀ x y z, op (op x y) z = op x (op y z)

/-- `(x*y)*z ≠ x*(y*z)` for all `x, y, z`. -/
def IsAntiAssoc {n : ℕ} (op : Fin n → Fin n → Fin n) : Prop :=
  ∀ x y z, op (op x y) z ≠ op x (op y z)

/-- `x*y = y*x` for all `x ≠ y`. -/
def IsComm {n : ℕ} (op : Fin n → Fin n → Fin n) : Prop :=
  ∀ x y, x ≠ y → op x y = op y x

/-- `x*y ≠ y*x` for all `x ≠ y`. -/
def IsAntiComm {n : ℕ} (op : Fin n → Fin n → Fin n) : Prop :=
  ∀ x y, x ≠ y → op x y ≠ op y x

/-- The operations counted by A079243. -/
def Admissible (n : ℕ) : Type :=
  {op : Fin n → Fin n → Fin n //
    IsAssoc op ∧ ¬ IsComm op ∧ ¬ IsAntiAssoc op ∧ IsAntiComm op}

/-- Two operations are isomorphic if a bijection of the underlying set carries one to the other. -/
def Iso {n : ℕ} (op op' : Fin n → Fin n → Fin n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (op a b) = op' (σ a) (σ b)

/-- `a(n)`: the number of isomorphism classes of admissible operations on a set of order `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card (Quot (fun p q : Admissible n => Iso p.1 q.1))

end Problem


