-- Prove2me | solution 1 for SoberonConvexBody.linearRadialSet_subset_closedBall_three_halves
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:11:09.42533+00:00
-- url     : https://prove2.me/submissions/10145fbd-b38f-4612-b240-14c142845241

import Mathlib
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Theorems.hex_a9.hex_65.Thm_SoberonConvexBody_direction_zero
import Theorems.hex_f8.hex_34.Thm_SoberonConvexBody_angularPerturbation_zero
import Theorems.hex_7b.hex_e7.Thm_SoberonConvexBody_BallCompactness_cfg_param
import Theorems.hex_7e.hex_19.Thm_SoberonConvexBody_BallReflection_reflection_apply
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
import Theorems.hex_d8.hex_98.Thm_SoberonConvexBody_norm_direction
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
attribute [local simp] SoberonConvexBody.BallCompactness.cfg_param
attribute [local simp] SoberonConvexBody.BallReflection.reflection_apply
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


attribute [local simp] SoberonConvexBody.direction_zero
attribute [local simp] SoberonConvexBody.angularPerturbation_zero

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped Pointwise
namespace SoberonConvexBody
theorem _root_.solution
    {tau eps M : ℝ} (_hM : 0 ≤ M)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (heM : |eps| * M ≤ 2) :
    linearRadialSet tau eps ⊆ Metric.closedBall (0 : E4) (3 / 2) := by
  intro x hx
  have hRupper :
      1 + (eps / 4) * angularPerturbation tau (direction x) ≤ (3 / 2 : ℝ) := by
    by_cases hx0 : x = 0
    · subst x
      simp only [direction_zero, angularPerturbation_zero, mul_zero, add_zero]
      norm_num
    · have hu : ‖direction x‖ = 1 := norm_direction hx0
      have hf := hbound (direction x) hu
      have habs : |eps * angularPerturbation tau (direction x)| ≤ 2 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hf (abs_nonneg eps)).trans heM
      have hup : eps * angularPerturbation tau (direction x) ≤ 2 :=
        le_of_abs_le habs
      nlinarith
  have hnorm : ‖x‖ ≤ 3 / 2 := hx.trans hRupper
  simpa [Metric.mem_closedBall, dist_zero_right] using hnorm
end SoberonConvexBody
