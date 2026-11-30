-- Prove2me | Definitions.hex_41.hex_65.Def_Scott1980_Neighborhood_Exercise722DFA
-- name    : Scott1980_Neighborhood_Exercise722DFA
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:08:00.245461+00:00
-- url     : https://prove2.me/theorems/416534ec-d8a5-5aca-84f0-6261a0748bfc
-- title:
--   Exercise722 DFA
-- statement:
--   Definitions and structural lemmas for Exercise722 DFA, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722DFA.lean

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Option
set_option autoImplicit true
namespace Scott1980.Neighborhood
namespace Exercise722
open scoped Computability
def sigmaDFA : DFA Bool Unit where
  step _ _ := ()
  start := ()
  accept := Set.univ
abbrev SingleState (σ : List Bool) : Type := Option (Fin (σ.length + 1))
def singleDFA (σ : List Bool) : DFA Bool (SingleState σ) where
  step s b := s.bind fun i =>
    if h : (i : ℕ) < σ.length then
      if σ.get ⟨i, h⟩ = b then some ⟨i + 1, by omega⟩ else none
    else none
  start := some ⟨0, by omega⟩
  accept := {some ⟨σ.length, by omega⟩}
example : Fintype (Unit) := inferInstance
example : DecidableEq (Unit) := inferInstance
example (σ : List Bool) : Fintype (SingleState σ) := by unfold SingleState; infer_instance
example (σ : List Bool) : DecidableEq (SingleState σ) := by unfold SingleState; infer_instance
example {σ₁ σ₂ : Type} [Fintype σ₁] [Fintype σ₂] : Fintype (σ₁ × σ₂) := inferInstance
example {σ₁ σ₂ : Type} [DecidableEq σ₁] [DecidableEq σ₂] : DecidableEq (σ₁ × σ₂) := inferInstance
end Exercise722
end Scott1980.Neighborhood


