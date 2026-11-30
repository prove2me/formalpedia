-- Prove2me | solution 2 for SoberonConvexBody.SphereGeometry.sphereVolume_frameStrips_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:47:00.762131+00:00
-- url     : https://prove2.me/submissions/b4346161-25f4-4f99-aebe-cea1ac3b23de

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Theorems.hex_0c.hex_49.Thm_SoberonConvexBody_SphereGeometry_sphereVolume_frameStrip_le
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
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
    (h : Real) (hh : 0 ≤ h) :
    sphereVolume (frameStrips q h) ≤ ENNReal.ofReal (256 * h) := by
  calc
    sphereVolume (frameStrips q h)
        ≤ ∑' i : Fin 4,
          sphereVolume {u : UnitSphere | |inner Real (u : V) (q i)| ≤ h} :=
      measure_iUnion_le _
    _ = ∑ i : Fin 4,
          sphereVolume {u : UnitSphere | |inner Real (u : V) (q i)| ≤ h} :=
      tsum_fintype _
    _ ≤ ∑ _i : Fin 4, ENNReal.ofReal (64 * h) := by
      apply Finset.sum_le_sum
      intro i _
      exact sphereVolume_frameStrip_le q hq i h hh
    _ = 4 * ENNReal.ofReal (64 * h) := by simp
    _ = ENNReal.ofReal (256 * h) := by
      rw [show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : Real) ≤ 4)]
      congr 1
      ring
end SoberonConvexBody.SphereGeometry
