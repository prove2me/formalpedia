-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.cubeAverage_character_framePolynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:11:38.931507+00:00
-- url     : https://prove2.me/submissions/5f702fb2-1e0b-4913-8e61-661947350a30

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Theorems.hex_f2.hex_69.Thm_SoberonConvexBody_SphereGeometry_coordinateCharacter_signChange

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution
    (tau : Real) (q : Fin 4 -> V) (I : Finset (Fin 4)) (u : UnitSphere)
    (hu : forall i : Fin 4, (u : V) i ≠ 0) :
    cubeAverage (fun v => coordinateCharacter I v * framePolynomial tau q v) u =
      coordinateCharacter I u * ((1 / 16 : Real) *
        ∑ s : SignQuad, cubeCharacter I s *
          framePolynomial tau q (sphereMap (signChange s) u)) := by
  unfold cubeAverage
  simp_rw [coordinateCharacter_signChange I _ u hu]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring
end SoberonConvexBody.SphereGeometry
