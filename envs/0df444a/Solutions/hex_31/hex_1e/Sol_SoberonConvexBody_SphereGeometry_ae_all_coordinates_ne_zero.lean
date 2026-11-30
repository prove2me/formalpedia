-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.ae_all_coordinates_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:03:27.898266+00:00
-- url     : https://prove2.me/submissions/6fb06a46-13a0-479f-b89f-4ea3f0da0dd4

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Theorems.hex_b7.hex_57.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinate_zero

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution :
    ∀ᵐ (u : UnitSphere) ∂ sphereVolume, forall i : Fin 4, (u : V) i ≠ 0 := by
  have : Countable (Fin 4) := inferInstance
  rw [ae_all_iff]
  intro i
  filter_upwards [compl_mem_ae_iff.2 (sphere_coordinate_zero i)] with u hu
  exact hu
end SoberonConvexBody.SphereGeometry
