-- Prove2me | solution 1 for SoberonConvexBody.Ellipsoid.integral_radius_remainder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:04:10.563601+00:00
-- url     : https://prove2.me/submissions/b9002f09-11b7-43c0-b81d-3918d8e81251

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_0a.hex_1b.Def_SoberonConvexBody_PolarGeneral
import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
import Theorems.hex_fd.hex_e9.Thm_SoberonConvexBody_Ellipsoid_ambientCharacter_sphere
import Theorems.hex_89.hex_89.Thm_SoberonConvexBody_Ellipsoid_firstPolynomial_eq
import Theorems.hex_f6.hex_d2.Thm_SoberonConvexBody_Ellipsoid_continuous_radius
import Theorems.hex_2d.hex_fd.Thm_SoberonConvexBody_Ellipsoid_radius_fourth_expansion
import Theorems.hex_fd.hex_3e.Thm_SoberonConvexBody_NearIdentity_equivalence_apply
import Theorems.hex_8a.hex_a6.Thm_SoberonConvexBody_SphereGeometry_continuous_quadraticSphere
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_a6.hex_ac.Thm_SoberonConvexBody_SphereGeometry_integrable_sign_mul_continuous
import Theorems.hex_e9.hex_3d.Thm_SoberonConvexBody_SphereGeometry_measurable_coordinateCharacter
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


attribute [local simp] SoberonConvexBody.Ellipsoid.ambientCharacter_sphere

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity
namespace SoberonConvexBody.Ellipsoid
theorem _root_.solution (e : E4 ≃ₗ[Real] E4) (t : E4) (beta : Real)
    (hb0 : 0 ≤ beta) (hb : beta ≤ 1/800)
    (he : forall x, norm (e x-x) ≤ beta*norm x) (ht : norm t ≤ beta)
    (I : Walsh4.Index) :
    |(∫ u : UnitSphere, coordinateCharacter I u * radius e t u ^ 4 ∂sphereVolume)-
      (∫ u : UnitSphere, coordinateCharacter I u * firstPolynomial e t u ∂sphereVolume)|
      ≤ sphereVolume.real Set.univ * (13000*beta^2) := by
  have hi := integrable_sign_mul_continuous (coordinateCharacter I)
    (fun u => radius e t u ^ 4) (measurable_coordinateCharacter I)
    (abs_coordinateCharacter I) ((continuous_radius e t).pow 4)
  have hj := integrable_sign_mul_continuous (coordinateCharacter I)
    (firstPolynomial e t) (measurable_coordinateCharacter I)
    (abs_coordinateCharacter I) (continuous_quadraticSphere 1 (fun i => -4*t i) (fun i j => 4*errorMatrix e i j))
  rw [← integral_sub hi hj]
  apply abs_integral_le_integral_abs.trans
  calc
    (∫ u : UnitSphere,
      |coordinateCharacter I u * radius e t u ^ 4-coordinateCharacter I u * firstPolynomial e t u|
        ∂sphereVolume)
      ≤ ∫ _u : UnitSphere, (13000*beta^2 : Real) ∂sphereVolume := by
        apply integral_mono (hi.sub hj).abs (integrable_const _)
        intro u
        change |coordinateCharacter I u * radius e t u ^ 4 - coordinateCharacter I u * firstPolynomial e t u| ≤ _
        rw [← mul_sub,abs_mul,abs_coordinateCharacter,one_mul,firstPolynomial_eq]
        exact radius_fourth_expansion e t beta hb0 hb he ht u
    _ = sphereVolume.real Set.univ * (13000*beta^2) := by simp [integral_const,smul_eq_mul]
end SoberonConvexBody.Ellipsoid
