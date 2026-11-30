-- Prove2me | Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
-- name    : Scott1980_Neighborhood_Exercise813a
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T22:32:36.594238+00:00
-- url     : https://prove2.me/theorems/3e304f03-81d4-429c-b875-b521b14c5e78
-- title:
--   Exercise813a
-- statement:
--   Definitions and structural lemmas for Exercise813a, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813a.lean

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem
def bitmaskOf (s : Finset ℕ) : ℕ := ∑ j ∈ s, 2 ^ j
def generator (i : ℕ) : Set ℕ := {n : ℕ | n.testBit i = true}
inductive GeneratedBy {α : Type*} (g : ℕ → Set α) : Set α → Prop
  | of (i : ℕ) : GeneratedBy g (g i)
  | univ : GeneratedBy g Set.univ
  | inter {X Y} : GeneratedBy g X → GeneratedBy g Y → GeneratedBy g (X ∩ Y)
  | union {X Y} : GeneratedBy g X → GeneratedBy g Y → GeneratedBy g (X ∪ Y)
  | compl {X} : GeneratedBy g X → GeneratedBy g Xᶜ
end Scott1980.Neighborhood


