-- Prove2me | solution 2 for SoberonConvexBody.SphereGeometry.integral_eq_zero_of_odd_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:41:21.370129+00:00
-- url     : https://prove2.me/submissions/06c0214e-6f95-4f2d-8de6-39841f942bc7

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Theorems.hex_af.hex_e8.Thm_SoberonConvexBody_SphereGeometry_integral_comp_sphereMap

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution
    (e : V ≃ₗᵢ[Real] V) (f : UnitSphere -> Real)
    (h : forall u, f (sphereMap e u) = -f u) :
    (∫ u, f u ∂ sphereVolume) = 0 := by
  have he := integral_comp_sphereMap e f
  simp_rw [h] at he
  rw [integral_neg] at he
  linarith
end SoberonConvexBody.SphereGeometry
