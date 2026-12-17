-- Prove2me | Definitions.hex_d5.hex_18.Def_Sublemma_Rem_mo_212332
-- name    : Sublemma_Rem_mo_212332
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:51.115451+00:00
-- url     : https://prove2.me/theorems/d518a434-91cb-5280-b7a3-b646e902b67b
-- title:
--   Helpers for mo:212332
-- statement:
--   Lean definitions for Minimum weight of a partial Latin rectangle with autotopism group C_2 and autoparatopism group S_3.
--
--   Source: https://mathoverflow.net/questions/212332
-- source:
--   https://mathoverflow.net/questions/212332

import Mathlib

set_option autoImplicit false

open scoped Pointwise

namespace Problem

/-- Disjoint union of the row, column and symbol index sets. -/
abbrev Idx (r s n : ℕ) := Fin r ⊕ Fin s ⊕ Fin n

/-- Which block (row = 0, column = 1, symbol = 2) an element belongs to. -/
def tag {r s n : ℕ} : Idx r s n → Fin 3
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

/-- The block of index `t`. -/
def blk {r s n : ℕ} (t : Fin 3) : Set (Idx r s n) := {x | tag x = t}

/-- The set of three blocks. -/
def blocks (r s n : ℕ) : Set (Set (Idx r s n)) := Set.range (fun t : Fin 3 => blk t)

/-- Partial Latin rectangle conditions, including the non-emptiness conditions (a), (b), (c). -/
def IsPLR {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n)) : Prop :=
  (∀ i j j', j ≠ j' → ∀ k, L i j = some k → L i j' ≠ some k) ∧
  (∀ i i' j, i ≠ i' → ∀ k, L i j = some k → L i' j ≠ some k) ∧
  (∀ i, ∃ j, (L i j).isSome) ∧
  (∀ j, ∃ i, (L i j).isSome) ∧
  (∀ k, ∃ i j, L i j = some k)

/-- Number of non-empty cells. -/
def weight {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin r × Fin s => (L p.1 p.2).isSome).card

/-- The cells of `L` encoded as 3-element subsets of `Idx r s n`. -/
def cells {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n)) : Set (Set (Idx r s n)) :=
  {c | ∃ i j k, L i j = some k ∧
    c = {Sum.inl i, Sum.inr (Sum.inl j), Sum.inr (Sum.inr k)}}

/-- Autotopism group: permutations of rows, columns, symbols preserving `L`. -/
def autotopismGroup {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n)) :
    Subgroup (Equiv.Perm (Idx r s n)) :=
  (⨅ t : Fin 3, MulAction.stabilizer (Equiv.Perm (Idx r s n)) (blk t : Set (Idx r s n))) ⊓
    MulAction.stabilizer (Equiv.Perm (Idx r s n)) (cells L)

/-- Autoparatopism group: autotopisms composed with conjugations (coordinate permutations). -/
def autoparatopismGroup {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n)) :
    Subgroup (Equiv.Perm (Idx r s n)) :=
  MulAction.stabilizer (Equiv.Perm (Idx r s n)) (blocks r s n) ⊓
    MulAction.stabilizer (Equiv.Perm (Idx r s n)) (cells L)

end Problem


