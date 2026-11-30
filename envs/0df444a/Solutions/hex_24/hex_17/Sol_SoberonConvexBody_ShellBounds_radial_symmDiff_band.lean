-- Prove2me | solution 1 for SoberonConvexBody.ShellBounds.radial_symmDiff_band
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:49:57.048317+00:00
-- url     : https://prove2.me/submissions/0b5e25be-9d6c-41d2-ba9e-6d930059c8d1

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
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
import Theorems.hex_d8.hex_98.Thm_SoberonConvexBody_norm_direction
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
theorem _root_.solution (tau eps B : Real) (hB : 0 < B)
    (hbound : forall u : E4, norm u = 1 -> |angularPerturbation tau u| ≤ B)
    {x : E4} (hx : x ∈ symmDiff (radialSet tau eps) (Metric.closedBall (0 : E4) 1)) :
    1 - |eps| * B < norm x ^ 4 ∧ norm x ^ 4 ≤ 1 + |eps| * B := by
  have hx0 : x ≠ 0 := by
    intro h
    subst x
    simp [Set.mem_symmDiff, radialSet, direction, angularPerturbation,
      Tensors.A, Tensors.A0, Tensors.C, Tensors.B, Tensors.nForm, Tensors.mForm] at hx
  have hf := hbound (direction x) (norm_direction hx0)
  have he : |eps * angularPerturbation tau (direction x)| ≤ |eps| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hf (abs_nonneg eps)
  have hlo := (abs_le.mp he).1
  have hup := (abs_le.mp he).2
  have hball : x ∈ Metric.closedBall (0 : E4) 1 ↔ norm x ^ 4 ≤ 1 := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact (pow_le_one_iff_of_nonneg (norm_nonneg x) (by norm_num : (4 : Nat) ≠ 0)).symm
  have heB : 0 ≤ |eps| * B := mul_nonneg (abs_nonneg eps) hB.le
  rw [Set.mem_symmDiff] at hx
  rcases hx with ⟨hr, hb⟩ | ⟨hb, hr⟩
  · change norm x ^ 4 ≤ 1 + eps * angularPerturbation tau (direction x) at hr
    have hn : 1 < norm x ^ 4 := lt_of_not_ge (fun h => hb (hball.mpr h))
    constructor <;> linarith
  · have hb' := hball.mp hb
    have hn : 1 + eps * angularPerturbation tau (direction x) < norm x ^ 4 :=
      lt_of_not_ge hr
    constructor <;> linarith
end SoberonConvexBody.ShellBounds
