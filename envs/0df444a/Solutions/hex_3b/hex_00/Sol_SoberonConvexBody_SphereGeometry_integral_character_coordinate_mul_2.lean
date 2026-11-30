-- Prove2me | solution 2 for SoberonConvexBody.SphereGeometry.integral_character_coordinate_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:34:10.643353+00:00
-- url     : https://prove2.me/submissions/77c9a17a-b429-4c2f-b150-915213581035

import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
import Theorems.hex_43.hex_06.Thm_SoberonConvexBody_SphereGeometry_quadratic_selection
import Theorems.hex_31.hex_1e.Thm_SoberonConvexBody_SphereGeometry_ae_all_coordinates_ne_zero
import Theorems.hex_8e.hex_62.Thm_SoberonConvexBody_SphereGeometry_character_mul_coordinates
import Theorems.hex_f2.hex_69.Thm_SoberonConvexBody_SphereGeometry_coordinateCharacter_signChange
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_a6.hex_ac.Thm_SoberonConvexBody_SphereGeometry_integrable_sign_mul_continuous
import Theorems.hex_19.hex_81.Thm_SoberonConvexBody_SphereGeometry_integral_cubeAverage
import Theorems.hex_e9.hex_3d.Thm_SoberonConvexBody_SphereGeometry_measurable_coordinateCharacter
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
attribute [local simp] SoberonConvexBody.SphereGeometry.coordinateReflection_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.signChange_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Walsh4.abs_char
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty
attribute [local simp] SoberonConvexBody.Walsh4.transform_empty



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution (I : Finset (Fin 4)) (hI : I.Nonempty)
    (k l : Fin 4) :
    (∫ u : UnitSphere,
      coordinateCharacter I u * ((u : V) k * (u : V) l) ∂sphereVolume) =
      if k ≠ l ∧ I = {k,l} then coordinateMoment {k,l} else 0 := by
  have hint := integrable_sign_mul_continuous (coordinateCharacter I)
    (fun u : UnitSphere => (u : V) k * (u : V) l) (measurable_coordinateCharacter I)
    (abs_coordinateCharacter I) (by fun_prop)
  have havg : cubeAverage (fun u : UnitSphere =>
        coordinateCharacter I u * ((u : V) k * (u : V) l))
      =ᵐ[sphereVolume]
        (fun u => if k ≠ l ∧ I = {k,l} then absCoordinateProduct {k,l} u else 0) := by
    filter_upwards [ae_all_coordinates_ne_zero] with u hu
    unfold cubeAverage
    simp_rw [coordinateCharacter_signChange I _ u hu, sphereMap_coe,
      signChange_apply]
    have hsum : (∑ s : SignQuad,
        (cubeCharacter I s * coordinateCharacter I u) *
          ((signFactor (quadPattern s k) * (u : V) k) *
           (signFactor (quadPattern s l) * (u : V) l))) =
        (∑ s : SignQuad, cubeCharacter I s *
          signFactor (quadPattern s k) * signFactor (quadPattern s l)) *
          (coordinateCharacter I u * ((u : V) k * (u : V) l)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      ring
    rw [hsum, quadratic_selection I hI]
    by_cases h : k ≠ l ∧ I = {k,l}
    · rcases h with ⟨hkl, rfl⟩
      have hm := character_mul_coordinates ({k,l} : Finset (Fin 4)) u
      simpa [hkl, Finset.prod_insert, Finset.prod_singleton, ← mul_assoc] using hm
    · simp [h]
  rw [← integral_cubeAverage _ hint, integral_congr_ae havg]
  by_cases h : k ≠ l ∧ I = {k,l}
  · simp [h, coordinateMoment]
  · simp [h]
end SoberonConvexBody.SphereGeometry
