-- Prove2me | Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
-- name    : CompositionAlgebras_Composition_Hurwitz
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T02:00:22.894051+00:00
-- url     : https://prove2.me/theorems/db74ccbb-2aab-4565-8927-71dcff972c31
-- title:
--   Hurwitz
-- statement:
--   Definitions and structural lemmas for Hurwitz, from Bryan Ehrlich (ehrlich-b/composition-algebras; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Euclidean composition algebras over the reals: Hurwitz's theorem, octonions, and Cayley-Dickson doubling development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean

import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Theorems.hex_89.hex_b8.Thm_CompositionAlgebra_comp
import Theorems.hex_22.hex_54.Thm_CompositionAlgebra_cstar_cstar
import Theorems.hex_3b.hex_de.Thm_CompositionAlgebra_cstar_one
import Theorems.hex_c1.hex_84.Thm_CompositionAlgebra_cstar_zero
import Theorems.hex_1b.hex_9b.Thm_CompositionAlgebra_ip_add_left
import Theorems.hex_1b.hex_c2.Thm_CompositionAlgebra_ip_add_right
import Theorems.hex_40.hex_f6.Thm_CompositionAlgebra_ip_neg_left
import Theorems.hex_3a.hex_bd.Thm_CompositionAlgebra_ip_neg_right
import Theorems.hex_6b.hex_9e.Thm_CompositionAlgebra_ip_one_one
import Theorems.hex_48.hex_54.Thm_CompositionAlgebra_ip_smul_left
import Theorems.hex_54.hex_8b.Thm_CompositionAlgebra_ip_smul_right
import Theorems.hex_0d.hex_14.Thm_CompositionAlgebra_ip_sub_left
import Theorems.hex_9a.hex_c5.Thm_CompositionAlgebra_ip_sub_right
import Theorems.hex_d5.hex_5e.Thm_CompositionAlgebra_ip_zero_left
import Theorems.hex_9a.hex_29.Thm_CompositionAlgebra_ip_zero_right
import Theorems.hex_14.hex_b7.Thm_CompositionAlgebra_nf_neg
attribute [local simp] CompositionAlgebra.cstar_cstar
attribute [local simp] CompositionAlgebra.cstar_one
attribute [local simp] CompositionAlgebra.cstar_zero
attribute [local simp] CompositionAlgebra.ip_add_left
attribute [local simp] CompositionAlgebra.ip_add_right
attribute [local simp] CompositionAlgebra.ip_neg_left
attribute [local simp] CompositionAlgebra.ip_neg_right
attribute [local simp] CompositionAlgebra.ip_one_one
attribute [local simp] CompositionAlgebra.ip_smul_left
attribute [local simp] CompositionAlgebra.ip_smul_right
attribute [local simp] CompositionAlgebra.ip_sub_left
attribute [local simp] CompositionAlgebra.ip_sub_right
attribute [local simp] CompositionAlgebra.ip_zero_left
attribute [local simp] CompositionAlgebra.ip_zero_right
attribute [local simp] CompositionAlgebra.nf_neg


set_option autoImplicit true
set_option linter.style.longLine false
namespace CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
omit [CompositionAlgebra C] [Nontrivial C] in
/-- Right multiplication, as an `ℝ`-linear map. -/
def mulRightL (u : C) : C →ₗ[ℝ] C where
  toFun x := x * u
  map_add' x y := add_mul x y u
  map_smul' r x := smul_mul_assoc r x u
omit [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C] in
@[simp] theorem mulRightL_apply (u x : C) : mulRightL u x = x * u := rfl
variable [FiniteDimensional ℝ C]
def toDualOn (A : Submodule ℝ C) : C →ₗ[ℝ] (A →ₗ[ℝ] ℝ) where
  toFun x := (B x).comp A.subtype
  map_add' x y := by ext a; simp
  map_smul' r x := by ext a; simp
def double (A : Submodule ℝ C) (u : C) : Submodule ℝ C := A ⊔ A.map (mulRightL u)
namespace IsCompSubalgebra
variable {A : Submodule ℝ C} (hA : IsCompSubalgebra A) {u : C}
  (hu : ∀ a ∈ A, ip u a = 0) (hnu : nf u = 1)
include hA
include hu hnu
end IsCompSubalgebra
end CompositionAlgebra


