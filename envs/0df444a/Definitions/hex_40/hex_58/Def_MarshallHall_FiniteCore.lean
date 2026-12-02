-- Prove2me | Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
-- name    : MarshallHall_FiniteCore
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T07:54:10.946527+00:00
-- url     : https://prove2.me/theorems/40581bd0-060c-5ed4-873d-8e84546ca9ec
-- title:
--   Finite Core
-- statement:
--   Definitions and structural lemmas for Finite Core, from Arthur Freitas Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz (Arthur742Ramos/GrushkoNeumannTheorem; substantive MarshallHall snapshot from Arthur742Ramos/MarshallHallTheorem; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Grushko–Neumann rank additivity theorem for free products of finitely generated groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean

import Definitions.hex_61.hex_7c.Def_MarshallHall_PartialAction
import Mathlib.GroupTheory.FreeGroup.Reduce
set_option autoImplicit true
open Function
noncomputable section
namespace MarshallHall
universe u
variable {α : Type u}
variable [DecidableEq α]
def signedLetter (x : α × Bool) : FreeGroup α :=
  if x.2 then FreeGroup.of x.1 else (FreeGroup.of x.1)⁻¹
def wordValue : List (α × Bool) → FreeGroup α
  | [] => 1
  | x :: w => signedLetter x * wordValue w
def actionStates : List (α × Bool) → List (FreeGroup α)
  | [] => [1]
  | x :: w => actionStates w ++ [signedLetter x * wordValue w]
def allActionStates : List (α × Bool) → Finset (FreeGroup α)
  | [] => (actionStates []).toFinset
  | x :: w => allActionStates w ∪ (actionStates (x :: w)).toFinset
def corePoints [DecidableEq (FreeGroup α)] (S : Finset (FreeGroup α)) (g : FreeGroup α) :
    Finset (FreeGroup α) :=
  S.biUnion (fun s => (allActionStates s.toWord)) ∪ allActionStates g.toWord
end MarshallHall


