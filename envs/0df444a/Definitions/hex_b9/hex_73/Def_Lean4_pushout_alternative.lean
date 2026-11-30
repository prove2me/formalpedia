-- Prove2me | Definitions.hex_b9.hex_73.Def_Lean4_pushout_alternative
-- name    : Lean4_pushout_alternative
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T06:07:31.565408+00:00
-- url     : https://prove2.me/theorems/b9732675-6ca4-52b4-9b8c-9307e0289fcf
-- title:
--   pushout alternative
-- statement:
--   Definitions and structural lemmas for pushout alternative, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/pushout_alternative.lean

import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
set_option autoImplicit true
universe u
open CategoryTheory
namespace PushoutAlternative
variable {X X₁ X₂ X₀ : Cat.{u, u}} {i₁: X₀ ⟶ X₁} {i₂ : X₀ ⟶ X₂} {j₁ : X₁ ⟶ X} {j₂: X₂ ⟶ X}
end PushoutAlternative


