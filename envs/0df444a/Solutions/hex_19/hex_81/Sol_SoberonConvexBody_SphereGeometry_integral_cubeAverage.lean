-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.integral_cubeAverage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:05:42.142643+00:00
-- url     : https://prove2.me/submissions/5a7fb766-fac8-41ea-a7c8-cfeccaff5d26

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Theorems.hex_af.hex_e8.Thm_SoberonConvexBody_SphereGeometry_integral_comp_sphereMap
import Theorems.hex_42.hex_d7.Thm_SoberonConvexBody_SphereGeometry_sphereMap_measurePreserving


set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution (f : UnitSphere -> Real)
    (hf : Integrable f sphereVolume) :
    (∫ u, cubeAverage f u ∂ sphereVolume) =
      ∫ u, f u ∂ sphereVolume := by
  have hfs (s : SignQuad) :
      Integrable (fun u => f (sphereMap (signChange s) u)) sphereVolume :=
    (sphereMap_measurePreserving (signChange s)).integrable_comp_of_integrable hf
  unfold cubeAverage
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun s _ => hfs s)]
  simp_rw [integral_comp_sphereMap]
  norm_num [SignQuad] <;> ring
end SoberonConvexBody.SphereGeometry
