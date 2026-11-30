-- Prove2me | solution 1 for SoberonConvexBody.RadialLocalization.volume_radial_symmDiff_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:07:09.223418+00:00
-- url     : https://prove2.me/submissions/42f471da-76cd-4716-8628-03db61435a18

import Definitions.hex_32.hex_05.Def_SoberonConvexBody_BallLocalization
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_72.hex_73.Def_SoberonConvexBody_RadialLocalization
import Theorems.hex_7b.hex_e7.Thm_SoberonConvexBody_BallCompactness_cfg_param
import Theorems.hex_7e.hex_19.Thm_SoberonConvexBody_BallReflection_reflection_apply
import Theorems.hex_fd.hex_e9.Thm_SoberonConvexBody_Ellipsoid_ambientCharacter_sphere
import Theorems.hex_fd.hex_3e.Thm_SoberonConvexBody_NearIdentity_equivalence_apply
import Theorems.hex_24.hex_17.Thm_SoberonConvexBody_ShellBounds_radial_symmDiff_band
import Theorems.hex_36.hex_bc.Thm_SoberonConvexBody_ShellBounds_radial_symmDiff_norm_bounds
import Theorems.hex_f0.hex_fb.Thm_SoberonConvexBody_ShellBounds_volume_shellStrips_le
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_6d.hex_9a.Thm_SoberonConvexBody_Tensors_IsONFrame_norm_eq_one
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
import Theorems.hex_d8.hex_98.Thm_SoberonConvexBody_norm_direction
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
attribute [local simp] SoberonConvexBody.BallCompactness.cfg_param
attribute [local simp] SoberonConvexBody.BallReflection.reflection_apply
attribute [local simp] SoberonConvexBody.Ellipsoid.ambientCharacter_sphere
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



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.RadialLocalization
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry ShellBounds BallLocal
namespace SoberonConvexBody.RadialLocalization
theorem _root_.solution (tau eps B : Real) (hB : 0 < B)
    (hsmall : |eps| * B ≤ 1/2)
    (hbound : forall u : E4, norm u=1 -> |angularPerturbation tau u| ≤ B) :
    volume (symmDiff (radialSet tau eps) (Metric.closedBall (0 : E4) 1))
      ≤ ENNReal.ofReal (128*B*|eps|) := by
  have hq : IsONFrame coordinateVector := by
    intro i j
    simp only [inner_coordinateVector_left,coordinateVector_apply]
  let E : Set E4 := shellStrips (1 - |eps| * B) (1 + |eps| * B) coordinateVector 1
  have hsub : symmDiff (radialSet tau eps) (Metric.closedBall (0 : E4) 1) ⊆ E := by
    intro x hx
    have hband := radial_symmDiff_band tau eps B hB hbound hx
    have hnorm := radial_symmDiff_norm_bounds tau eps B hB hsmall hbound hx
    have hx0 : x ≠ 0 := by intro hz; simp [hz] at hnorm; linarith
    refine ⟨hband.1,hband.2,0,?_⟩
    have h := abs_real_inner_le_norm (direction x) (coordinateVector 0)
    simpa only [norm_direction hx0,hq.norm_eq_one,mul_one] using h
  have heB : 0 ≤ |eps| * B := mul_nonneg (abs_nonneg eps) hB.le
  calc
    volume (symmDiff (radialSet tau eps) (Metric.closedBall (0 : E4) 1))
        ≤ volume E := measure_mono hsub
    _ ≤ ENNReal.ofReal (64*1*((1 + |eps| * B)-(1 - |eps| * B))) :=
      volume_shellStrips_le _ _ (by linarith) (by linarith) coordinateVector hq 1 (by norm_num)
    _ = ENNReal.ofReal (128*B*|eps|) := by congr 1; ring
end SoberonConvexBody.RadialLocalization
