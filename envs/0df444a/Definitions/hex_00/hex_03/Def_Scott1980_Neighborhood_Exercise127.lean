-- Prove2me | Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
-- name    : Scott1980_Neighborhood_Exercise127
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T08:07:09.322206+00:00
-- url     : https://prove2.me/theorems/00033763-d252-5604-9396-6aa3ed9cc4f6
-- title:
--   Exercise127
-- statement:
--   Definitions and structural lemmas for Exercise127, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise127.lean

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Mathlib.Tactic
set_option autoImplicit true
namespace Scott1980.Neighborhood
namespace NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
def Bounded (X : Set V.Element) : Prop := ∃ y : V.Element, ∀ x ∈ X, x ≤ y
def upperBounds (X : Set V.Element) : Set V.Element := {y | ∀ x ∈ X, x ≤ y}
theorem upperBounds_nonempty {X : Set V.Element} (hX : V.Bounded X) :
    (V.upperBounds X).Nonempty :=
  hX.imp fun _ hy => hy
def sSup (X : Set V.Element) (hX : V.Bounded X) : V.Element :=
  V.sInf (V.upperBounds X) (V.upperBounds_nonempty hX)
def pairSeq (U W : Set α) : ℕ → Set α := fun i => if i = 0 then U else W
end NeighborhoodSystem
end Scott1980.Neighborhood


