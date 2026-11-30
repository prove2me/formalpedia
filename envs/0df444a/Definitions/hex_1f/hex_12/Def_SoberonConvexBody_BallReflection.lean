-- Prove2me | Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
-- name    : SoberonConvexBody_BallReflection
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:54:21.292586+00:00
-- url     : https://prove2.me/theorems/1f125c98-508f-4ff0-be87-89bf883af44a
-- title:
--   Ball Reflection
-- statement:
--   Definitions and structural lemmas for Ball Reflection, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Theorems.hex_fd.hex_e9.Thm_SoberonConvexBody_Ellipsoid_ambientCharacter_sphere
import Theorems.hex_fd.hex_3e.Thm_SoberonConvexBody_NearIdentity_equivalence_apply
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
attribute [local simp] SoberonConvexBody.Ellipsoid.ambientCharacter_sphere
attribute [local simp] SoberonConvexBody.NearIdentity.equivalence_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.coordinateReflection_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.signChange_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.coordinateVector_apply
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_left
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_right
attribute [local simp] SoberonConvexBody.Tensors.norm_coordinateVector
attribute [local simp] SoberonConvexBody.Walsh4.abs_char
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty
attribute [local simp] SoberonConvexBody.Walsh4.transform_empty
attribute [local simp] SoberonConvexBody.radialMeasure_zero


set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal
instance ballMeasure_finite : IsFiniteMeasure ballMeasure := by
  letI : Fact ((volume : Measure E4) (Metric.closedBall 0 1) < ⊤) :=
    ⟨(isCompact_closedBall (0 : E4) 1).measure_lt_top⟩
  exact MeasureTheory.Restrict.isFiniteMeasure volume
def normalKernel (a : E4) : Submodule Real E4 where
  carrier := {x | inner Real x a=0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change inner Real x a=0 at hx
    change inner Real y a=0 at hy
    change inner Real (x+y) a=0
    simp only [inner_add_left,hx,hy,add_zero]
  smul_mem' := by
    intro r x hx
    change inner Real x a=0 at hx
    change inner Real (r • x) a=0
    simp only [real_inner_smul_left,hx,mul_zero]
def reflectFun (a : E4) (x : E4) : E4 := x-(2*inner Real x a) • a
theorem reflectFun_inner_self (a x : E4) (ha : norm a=1) :
    inner Real (reflectFun a x) a = -inner Real x a := by
  have ha2 : inner Real a a=1 := by rw [real_inner_self_eq_norm_sq,ha]; norm_num
  simp only [reflectFun,inner_sub_left,real_inner_smul_left,ha2,mul_one]
  ring
theorem reflectFun_involution (a : E4) (ha : norm a=1) (x : E4) :
    reflectFun a (reflectFun a x)=x := by
  rw [reflectFun,reflectFun_inner_self a x ha]
  simp [reflectFun,neg_smul]
def reflection (a : E4) (ha : norm a=1) : E4 ≃ₗᵢ[Real] E4 where
  toFun := reflectFun a
  invFun := reflectFun a
  left_inv := reflectFun_involution a ha
  right_inv := reflectFun_involution a ha
  map_add' x y := by
    simp only [reflectFun,inner_add_left,mul_add,add_smul]
    abel
  map_smul' r x := by
    simp only [reflectFun,real_inner_smul_left,smul_sub,smul_smul,RingHom.id_apply]
    congr 1
    ring
  norm_map' x := by
    have ha2 : inner Real a a=1 := by rw [real_inner_self_eq_norm_sq,ha]; norm_num
    have hs : norm (reflectFun a x)^2=norm x^2 := by
      simp only [← real_inner_self_eq_norm_sq,reflectFun,inner_sub_left,inner_sub_right,
        real_inner_smul_left,real_inner_smul_right,real_inner_comm a x,ha2]
      ring
    calc norm (reflectFun a x) = Real.sqrt (norm (reflectFun a x)^2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (norm x^2) := by rw [hs]
      _ = norm x := Real.sqrt_sq (norm_nonneg _)
def single (a : E4) (t : Real) (x : E4) : Real := closedSign (inner Real x a-t)
def pair (a b : E4) (x : E4) : Real := single a 0 x * single b 0 x
end SoberonConvexBody.BallReflection


