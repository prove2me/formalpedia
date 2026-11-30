-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.integral_character_quadraticSphere_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:53:59.25712+00:00
-- url     : https://prove2.me/submissions/41700ada-9161-4a3d-8bd6-8ccc44750d45

import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
import Theorems.hex_d9.hex_e6.Thm_SoberonConvexBody_SphereGeometry_integral_character_quadraticSphere
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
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
theorem _root_.solution
    (k l : Fin 4) (hkl : k ≠ l) (a : Real) (b : Fin 4 -> Real)
    (m : Fin 4 -> Fin 4 -> Real) :
    (∫ u : UnitSphere, coordinateCharacter {k,l} u * quadraticSphere a b m u
      ∂sphereVolume) = (m k l + m l k) * coordinateMoment {k,l} := by
  rw [integral_character_quadraticSphere {k,l} (by simp)]
  fin_cases k <;> fin_cases l <;> (try contradiction) <;>
    (simp (config := { decide := true }) [Fin.sum_univ_succ]
     try rw [Finset.pair_comm 1 0]
     try rw [Finset.pair_comm 2 0]
     try rw [Finset.pair_comm 3 0]
     try rw [Finset.pair_comm 2 1]
     try rw [Finset.pair_comm 3 1]
     try rw [Finset.pair_comm 3 2]
     ring)
end SoberonConvexBody.SphereGeometry
