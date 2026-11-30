-- Prove2me | Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
-- name    : CompositionAlgebras_Composition_Defs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:00:18.237505+00:00
-- url     : https://prove2.me/theorems/f068629f-abc7-4d72-83ef-083adb066b4f
-- title:
--   Defs
-- statement:
--   Definitions and structural lemmas for Defs, from Bryan Ehrlich (ehrlich-b/composition-algebras; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Euclidean composition algebras over the reals: Hurwitz's theorem, octonions, and Cayley-Dickson doubling development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
set_option autoImplicit true
set_option linter.style.longLine false
universe u
class CompositionAlgebra (C : Type u) [NonAssocRing C] [Module ℝ C]
    [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] where
  /-- The defining bilinear form. -/
  B : C →ₗ[ℝ] C →ₗ[ℝ] ℝ
  /-- The form is symmetric. -/
  B_symm : ∀ x y, B x y = B y x
  /-- The form is positive definite. -/
  B_pos : ∀ x : C, x ≠ 0 → 0 < B x x
  /-- The **composition law**: the associated quadratic form is multiplicative. -/
  B_comp : ∀ x y : C, B (x * y) (x * y) = B x x * B y y
namespace CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C]
def ip (x y : C) : ℝ := B x y
def nf (x : C) : ℝ := B x x
def cstar (x : C) : C := (2 * ip x 1) • (1 : C) - x
def IsPure (x : C) : Prop := ip x 1 = 0
def impart (x : C) : C := x - (ip x 1) • (1 : C)
end CompositionAlgebra


