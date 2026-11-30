-- Prove2me | Definitions.hex_27.hex_5f.Def_Scott1980_Neighborhood_Theorem46
-- name    : Scott1980_Neighborhood_Theorem46
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:04:52.273163+00:00
-- url     : https://prove2.me/theorems/275f6025-9fd1-55ff-8480-54dba3b93b62
-- title:
--   Theorem46
-- statement:
--   Definitions and structural lemmas for Theorem46, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem46.lean

import Mathlib.Tactic
set_option autoImplicit true
namespace Scott1980.Neighborhood
universe u v
structure PeanoModel (N : Type u) where
  /-- The distinguished zero `0 ∈ N`. -/
  zero : N
  /-- The unary successor `⁺ : N → N`. -/
  succ : N → N
  /-- **4.5(i)** `0 ≠ n⁺`. -/
  zero_ne_succ : ∀ n, zero ≠ succ n
  /-- **4.5(ii)** the successor is one-one. -/
  succ_injective : Function.Injective succ
  /-- **4.5(iii)** the induction principle (point form of `x⁺ ⊆ x ⟹ x = N`). -/
  induction : ∀ (s : Set N), zero ∈ s → (∀ n ∈ s, succ n ∈ s) → ∀ n, n ∈ s
namespace PeanoModel
variable {M : Type u} {N : Type v}
inductive Graph (P : PeanoModel M) (Q : PeanoModel N) : M → N → Prop
  | base : Graph P Q P.zero Q.zero
  | step : ∀ {m n}, Graph P Q m n → Graph P Q (P.succ m) (Q.succ n)
end PeanoModel
end Scott1980.Neighborhood


