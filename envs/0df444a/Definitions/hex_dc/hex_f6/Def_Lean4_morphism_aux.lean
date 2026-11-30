-- Prove2me | Definitions.hex_dc.hex_f6.Def_Lean4_morphism_aux
-- name    : Lean4_morphism_aux
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T06:10:35.799027+00:00
-- url     : https://prove2.me/theorems/dcf63213-c83e-5e11-8e17-45e20d4a0b1d
-- title:
--   morphism aux
-- statement:
--   Definitions and structural lemmas for morphism aux, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/morphism_aux.lean

import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Category.Cat
set_option autoImplicit true
open CategoryTheory
universe u
variable {C C' : CategoryTheory.Cat.{u, u}}
lemma obj_eq_obj_of_eq {F₁ F₂ : C ⥤ C'} (h : F₁ = F₂) (x : C) : F₁.obj x = F₂.obj x :=
  congrFun (congrArg Prefunctor.obj (congrArg Functor.toPrefunctor h)) x


