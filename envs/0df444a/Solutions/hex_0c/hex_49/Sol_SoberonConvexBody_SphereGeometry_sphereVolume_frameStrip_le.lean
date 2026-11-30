-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.sphereVolume_frameStrip_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:33:21.445248+00:00
-- url     : https://prove2.me/submissions/cdcf8f0d-c512-41ca-9c88-08eede7755a4

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Theorems.hex_ff.hex_bb.Thm_SoberonConvexBody_SphereGeometry_sphereVolume_coordinateStrip_le
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_42.hex_d7.Thm_SoberonConvexBody_SphereGeometry_sphereMap_measurePreserving
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_92.hex_39.Thm_SoberonConvexBody_Tensors_IsONFrame_inner_toIsometry
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.coordinateReflection_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution (q : Fin 4 -> V) (hq : Tensors.IsONFrame q)
    (i : Fin 4) (h : Real) (hh : 0 ≤ h) :
    sphereVolume {u : UnitSphere | |inner Real (u : V) (q i)| ≤ h}
      ≤ ENNReal.ofReal (64 * h) := by
  let e := hq.toIsometry
  let S : Set UnitSphere := {u | |inner Real (u : V) (q i)| ≤ h}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hp : (sphereMap e) ⁻¹' S = coordinateStrip i h := by
    ext u
    simp only [Set.mem_preimage, S, coordinateStrip, Set.mem_setOf_eq, sphereMap_coe]
    rw [hq.inner_toIsometry]
  have heq : sphereVolume S = sphereVolume (coordinateStrip i h) := by
    calc
      sphereVolume S = (Measure.map (sphereMap e) sphereVolume) S := by
        rw [(sphereMap_measurePreserving e).map_eq]
      _ = sphereVolume ((sphereMap e) ⁻¹' S) := by
        rw [Measure.map_apply (sphereMap e).continuous.measurable hS]
      _ = sphereVolume (coordinateStrip i h) := by rw [hp]
  exact heq.le.trans (sphereVolume_coordinateStrip_le i h hh)
end SoberonConvexBody.SphereGeometry
