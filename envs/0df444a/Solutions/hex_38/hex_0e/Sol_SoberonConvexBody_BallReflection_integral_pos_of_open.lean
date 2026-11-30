-- Prove2me | solution 1 for SoberonConvexBody.BallReflection.integral_pos_of_open
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:58:21.301625+00:00
-- url     : https://prove2.me/submissions/3e52de64-52c5-4a10-968c-448b6e47bfc8

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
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


attribute [local simp] SoberonConvexBody.BallReflection.reflection_apply

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal
namespace SoberonConvexBody.BallReflection
theorem _root_.solution (f : E4 -> Real) (hi : Integrable f ballMeasure)
    (h0 : forall x, 0 ≤ f x) (S : Set E4) (hS : IsOpen S) (hne : S.Nonempty)
    (hsub : S ⊆ Metric.closedBall (0 : E4) 1) (hfS : ∀ x ∈ S, 2 ≤ f x) :
    0 < ∫ x, f x ∂ballMeasure := by
  have hms : ballMeasure S = volume S := by
    rw [ballMeasure,Measure.restrict_apply hS.measurableSet,Set.inter_eq_left.mpr hsub]
  have hpos : 0 < ballMeasure S := by rw [hms]; exact hS.measure_pos volume hne
  have hreal : 0 < ballMeasure.real S := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hlow : 2*ballMeasure.real S ≤ ∫ x, f x ∂ballMeasure := by
    calc
      2*ballMeasure.real S = ∫ x, S.indicator (fun _ : E4 => (2 : Real)) x ∂ballMeasure := by
        rw [integral_indicator hS.measurableSet]
        simp [integral_const,smul_eq_mul,mul_comm,Measure.real,Measure.restrict_apply_univ]
      _ ≤ ∫ x, f x ∂ballMeasure := by
        apply integral_mono ((integrable_const (2 : Real)).indicator hS.measurableSet) hi
        intro x
        by_cases hx : x ∈ S
        · simpa [hx] using hfS x hx
        · simpa [hx] using h0 x
  linarith
end SoberonConvexBody.BallReflection
