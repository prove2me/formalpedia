-- Prove2me | Definitions.hex_d1.hex_69.Def_Scott1980_Neighborhood_Exercise514
-- name    : Scott1980_Neighborhood_Exercise514
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:48:45.91428+00:00
-- url     : https://prove2.me/theorems/d169e4d1-9516-5fa7-ad46-bc803306e3be
-- title:
--   Exercise514
-- statement:
--   Definitions and structural lemmas for Exercise514, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise514.lean

import Definitions.hex_63.hex_e8.Def_Scott1980_Neighborhood_Exercise513
import Mathlib.Data.List.Basic
set_option autoImplicit true
namespace Scott1980.Neighborhood.Exercise514
open Scott1980.Neighborhood.Exercise513
def tag : List ℕ → ℕ → ℕ
  | [], m => num 0 m
  | (n :: ns), m => num (n + 1) (tag ns m)
def entries (ns : List ℕ) : Set ℕ := {n | n ∈ ns}
def Fun (u : Set ℕ) (x : Set ℕ) : Set ℕ :=
  {m | ∃ ns, (∀ n ∈ ns, n ∈ x) ∧ tag ns m ∈ u}
def Graph (f : Set ℕ → Set ℕ) : Set ℕ :=
  {c | ∃ ns m, c = tag ns m ∧ m ∈ f (entries ns)}
def IsApprox (f : Set ℕ → Set ℕ) : Prop :=
  (∀ ⦃x x' : Set ℕ⦄, x ⊆ x' → f x ⊆ f x') ∧
    ∀ x m, m ∈ f x → ∃ ns, (∀ n ∈ ns, n ∈ x) ∧ m ∈ f (entries ns)
end Scott1980.Neighborhood.Exercise514


