-- Prove2me | Definitions.hex_7f.hex_62.Def_B66P0104
-- name    : B66P0104
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:26:28.495329+00:00
-- url     : https://prove2.me/theorems/7f620592-52bf-5830-8f07-7b05d9753a2d
-- title:
--   Circuit families of a finite matroid before and after a single basis exchange
-- statement:
--   The circuit family consists of actual sets, not their external labels. Affected labels exclude the pivot and are selected by membership of the removed element in the old fundamental circuit.
-- source:
--   Formalized research result, inventory entry P01-04.

import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.SetTheory.Cardinal.Finite

namespace B66P01_04

def swapped {α : Type*} (B : Set α) (z x : α) : Set α := insert x (B \ {z})

/-- The set of actual circuits, not the list of their external indices. -/
def family {α : Type*} (M : Matroid α) (B : Set α) : Set (Set α) :=
  {C | ∃ y ∈ M.E \ B, M.fundCircuit y B = C}

def affected {α : Type*} (M : Matroid α) (B : Set α) (z x : α) : Set α :=
  {y | y ∈ M.E \ B ∧ y ≠ x ∧ z ∈ M.fundCircuit y B}

end B66P01_04


