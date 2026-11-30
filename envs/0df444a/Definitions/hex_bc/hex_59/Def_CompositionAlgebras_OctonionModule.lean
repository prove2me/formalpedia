-- Prove2me | Definitions.hex_bc.hex_59.Def_CompositionAlgebras_OctonionModule
-- name    : CompositionAlgebras_OctonionModule
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T04:01:10.668414+00:00
-- url     : https://prove2.me/theorems/bc592a02-a4e4-4098-9326-3442e5dfe525
-- title:
--   Octonion Module
-- statement:
--   Definitions and structural lemmas for Octonion Module, from Bryan Ehrlich (ehrlich-b/composition-algebras; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Euclidean composition algebras over the reals: Hurwitz's theorem, octonions, and Cayley-Dickson doubling development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionModule.lean

import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Theorems.hex_6d.hex_62.Thm_Octonion_ext
attribute [local ext] Octonion.ext


set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
namespace Octonion
instance instAddCommGroup : AddCommGroup Octonion where
  add := (· + ·)
  add_assoc a b c := by ext i; exact add_assoc _ _ _
  zero := 0
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_add a := by ext i; exact zero_add _
  add_zero a := by ext i; exact add_zero _
  neg := Neg.neg
  neg_add_cancel a := by ext i; exact neg_add_cancel _
  add_comm a b := by ext i; exact add_comm _ _
instance instModule : Module ℝ Octonion where
  smul := (· • ·)
  one_smul a := by ext i; exact one_mul _
  mul_smul r s a := by ext i; exact mul_assoc _ _ _
  smul_zero r := by ext i; exact mul_zero _
  smul_add r a b := by ext i; exact mul_add _ _ _
  add_smul r s a := by ext i; exact add_mul _ _ _
  zero_smul a := by ext i; exact zero_mul _
def octIp (x y : Octonion) : ℝ := ∑ i, x.coords i * y.coords i
def coordsEquiv : Octonion ≃ₗ[ℝ] (Fin 8 → ℝ) where
  toFun a := a.coords
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨c⟩
  left_inv a := by cases a; rfl
  right_inv c := rfl
instance instFiniteDimensional : FiniteDimensional ℝ Octonion :=
  Module.Finite.equiv coordsEquiv.symm
end Octonion


