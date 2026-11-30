-- Prove2me | solution 1 for SoberonConvexBody.shrunkenLinearRadialSet_subset_radialSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:14:36.764632+00:00
-- url     : https://prove2.me/submissions/4bd02006-4d53-4f36-a23b-acf2251eecca

import Mathlib
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Definitions.hex_9c.hex_68.Def_SoberonConvexBody_RadialComparison
import Theorems.hex_c3.hex_a7.Thm_SoberonConvexBody_shrunken_linear_fourth_le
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
import Theorems.hex_f8.hex_34.Thm_SoberonConvexBody_angularPerturbation_zero
import Theorems.hex_a9.hex_65.Thm_SoberonConvexBody_direction_zero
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
attribute [local simp] SoberonConvexBody.angularPerturbation_zero
attribute [local simp] SoberonConvexBody.direction_zero
attribute [local simp] SoberonConvexBody.radialMeasure_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
namespace SoberonConvexBody
theorem _root_.solution
    {tau eps M D : ℝ} (_hM : 0 ≤ M)
    (hD : M^2 ≤ D)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (heM : |eps| * M ≤ 1)
    (hsmallD : D * eps^2 ≤ 1 / 4) :
    shrunkenLinearRadialSet tau eps D ⊆ radialSet tau eps := by
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    simp [radialSet, angularPerturbation_zero]
  · have hu : ‖direction x‖ = 1 := norm_direction hx0
    have hf := hbound (direction x) hu
    let a : ℝ := eps * angularPerturbation tau (direction x)
    let d : ℝ := D * eps^2
    have ha : |a| ≤ 1 := by
      dsimp [a]
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hf (abs_nonneg eps)).trans heM
    have habs : |a| ≤ |eps| * M := by
      dsimp [a]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hf (abs_nonneg eps)
    have ha2 : a^2 ≤ eps^2 * M^2 := by
      calc
        a^2 = |a|^2 := by rw [sq_abs]
        _ ≤ (|eps| * M)^2 :=
          pow_le_pow_left₀ (abs_nonneg a) habs 2
        _ = eps^2 * M^2 := by rw [mul_pow, sq_abs]
    have hd0 : 0 ≤ d := by
      dsimp [d]
      have hD0 : 0 ≤ D := le_trans (sq_nonneg M) hD
      positivity
    have ha2d : a^2 ≤ d := by
      have hmul := mul_le_mul_of_nonneg_left hD (sq_nonneg eps)
      dsimp [d]
      nlinarith
    have hdsmall : d ≤ 1 / 4 := by simpa [d] using hsmallD
    have hs4 : (1 + a / 4 - d)^4 ≤ 1 + a :=
      shrunken_linear_fourth_le ha hd0 ha2d hdsmall
    have hnorm : ‖x‖ ≤ 1 + a / 4 - d := by
      change ‖x‖ ≤ 1 + (eps / 4) * angularPerturbation tau (direction x) - D * eps^2 at hx
      dsimp [a, d]
      convert hx using 1; ring
    have hpow : ‖x‖^4 ≤ (1 + a / 4 - d)^4 :=
      pow_le_pow_left₀ (norm_nonneg x) hnorm 4
    change ‖x‖^4 ≤ 1 + eps * angularPerturbation tau (direction x)
    dsimp [a] at hs4 ⊢
    exact hpow.trans (by simpa [d] using hs4)
end SoberonConvexBody
