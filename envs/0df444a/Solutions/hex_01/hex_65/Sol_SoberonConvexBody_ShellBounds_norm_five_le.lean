-- Prove2me | solution 1 for SoberonConvexBody.ShellBounds.norm_five_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:50:30.434923+00:00
-- url     : https://prove2.me/submissions/ba37c289-2758-4387-b91b-80c17ff0c455

import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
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
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry
namespace SoberonConvexBody.ShellBounds
theorem _root_.solution (v : E5) (a : Real) (ha : 0 ≤ a)
    (hcoord : forall i, |v i| ≤ a) : norm v ≤ 5*a := by
  have hsq (i : Fin 5) : (v i)^2 ≤ a^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (v i)) (hcoord i) 2
  have hsum : (∑ i : Fin 5, (v i)^2) ≤ 5*a^2 := by
    calc
      (∑ i : Fin 5, (v i)^2) ≤ ∑ _i : Fin 5, a^2 := Finset.sum_le_sum (fun i _ => hsq i)
      _ = 5*a^2 := by simp
  have hn : norm v ^ 2 ≤ (5*a)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    nlinarith [sq_nonneg a]
  exact le_of_pow_le_pow_left₀ (by norm_num : (2 : Nat) ≠ 0) (by positivity) hn
end SoberonConvexBody.ShellBounds
