-- Prove2me | solution 2 for SoberonConvexBody.SphereGeometry.quadratic_selection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:32:01.713573+00:00
-- url     : https://prove2.me/submissions/b4b208de-ed5a-4315-9adf-896deb3a3087

import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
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


section
noncomputable section
namespace SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem cast_signZ (b : Bool) : (signZ b : Real) = signFactor b := by
  cases b <;> norm_num [signZ, signFactor]
private theorem cast_characterZ (I : Finset (Fin 4)) (s : SignQuad) :
    (characterZ I s : Real) = cubeCharacter I s := by
  simp [characterZ, cubeCharacter, cast_signZ]
private theorem quadratic_selection_Z : forall I : Finset (Fin 4), I.Nonempty ->
    forall k l : Fin 4,
    (∑ s : SignQuad, characterZ I s *
      signZ (quadPattern s k) * signZ (quadPattern s l)) =
      if k ≠ l ∧ I = {k,l} then (16 : Int) else 0 := by
  decide
end SoberonConvexBody.SphereGeometry
end
end

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution (I : Finset (Fin 4)) (hI : I.Nonempty) (k l : Fin 4) :
    (∑ s : SignQuad, cubeCharacter I s *
      signFactor (quadPattern s k) * signFactor (quadPattern s l)) =
      if k ≠ l ∧ I = {k,l} then (16 : Real) else 0 := by
  have h := quadratic_selection_Z I hI k l
  have h' := congrArg (fun z : Int => (z : Real)) h
  simpa [Int.cast_sum, Int.cast_mul, cast_characterZ, cast_signZ] using h'
end SoberonConvexBody.SphereGeometry
