-- Prove2me | Definitions.hex_97.hex_77.Def_Scott1980_Neighborhood_Exercise722Cat
-- name    : Scott1980_Neighborhood_Exercise722Cat
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:09:30.486133+00:00
-- url     : https://prove2.me/theorems/97772145-1972-4d2c-9fce-23a1d484225d
-- title:
--   Exercise722 Cat
-- statement:
--   Definitions and structural lemmas for Exercise722 Cat, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Cat.lean

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.EpsilonNFA
set_option autoImplicit true
namespace Scott1980.Neighborhood
namespace Exercise722
open scoped Computability
open Sum Set
variable {σ₁ σ₂ : Type}
def catEps (M₁ : NFA Bool σ₁) (M₂ : NFA Bool σ₂) : εNFA Bool (σ₁ ⊕ σ₂) where
  step s a :=
    match s, a with
    | inl s, some c => inl '' M₁.step s c
    | inl s, none   => {t | s ∈ M₁.accept ∧ t ∈ inr '' M₂.start}
    | inr s, some c => inr '' M₂.step s c
    | inr _, none   => ∅
  start := inl '' M₁.start
  accept := inr '' M₂.accept
variable (M₁ : NFA Bool σ₁) (M₂ : NFA Bool σ₂)
example [Fintype σ₁] [Fintype σ₂] : Fintype (σ₁ ⊕ σ₂) := inferInstance
end Exercise722
end Scott1980.Neighborhood


