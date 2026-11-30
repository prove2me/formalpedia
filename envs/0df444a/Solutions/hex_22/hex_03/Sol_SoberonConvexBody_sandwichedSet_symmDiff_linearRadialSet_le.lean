-- Prove2me | solution 1 for SoberonConvexBody.sandwichedSet_symmDiff_linearRadialSet_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:15:45.409098+00:00
-- url     : https://prove2.me/submissions/d1ea38d9-8124-4d5a-804b-f99c4c51b51c

import Mathlib
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Theorems.hex_a9.hex_65.Thm_SoberonConvexBody_direction_zero
import Theorems.hex_f8.hex_34.Thm_SoberonConvexBody_angularPerturbation_zero
import Theorems.hex_c1.hex_8e.Thm_SoberonConvexBody_measurableSet_linearRadialSet
import Theorems.hex_0b.hex_dc.Thm_SoberonConvexBody_linearRadialSet_subset_closedBall_three_halves
import Theorems.hex_e9.hex_24.Thm_SoberonConvexBody_smul_linearRadialSet_subset_shrunken
import Theorems.hex_2e.hex_12.Thm_SoberonConvexBody_volumeReal_smul_E4
import Theorems.hex_d0.hex_a9.Thm_SoberonConvexBody_one_sub_one_sub_pow_four_le
import Theorems.hex_37.hex_1c.Thm_SoberonConvexBody_symmDiff_eq_sdiff_of_subset
import Theorems.hex_7b.hex_e7.Thm_SoberonConvexBody_BallCompactness_cfg_param
import Theorems.hex_7e.hex_19.Thm_SoberonConvexBody_BallReflection_reflection_apply
import Theorems.hex_fd.hex_e9.Thm_SoberonConvexBody_Ellipsoid_ambientCharacter_sphere
import Theorems.hex_fd.hex_3e.Thm_SoberonConvexBody_NearIdentity_equivalence_apply
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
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


attribute [local simp] SoberonConvexBody.direction_zero
attribute [local simp] SoberonConvexBody.angularPerturbation_zero

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped Pointwise
namespace SoberonConvexBody
theorem _root_.solution
    {B : Set E4} {tau eps M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (heM : |eps| * M ≤ 2)
    (hdelta : 2 * D * eps^2 < 1)
    (hinner : shrunkenLinearRadialSet tau eps D ⊆ B)
    (houter : B ⊆ linearRadialSet tau eps) :
    volume.real (symmDiff B (linearRadialSet tau eps)) ≤
      8 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2 := by
  let A : Set E4 := linearRadialSet tau eps
  let r : ℝ := 1 - 2 * D * eps^2
  have hr : 0 < r := by
    dsimp [r]
    linarith
  have hr0 : 0 ≤ r := le_of_lt hr
  have hr1 : r ≤ 1 := by
    dsimp [r]
    nlinarith [mul_nonneg hD (sq_nonneg eps)]
  have hscale_inner : r • A ⊆ B := by
    dsimp [A, r]
    exact (smul_linearRadialSet_subset_shrunken hM hD hbound heM hdelta).trans hinner
  have hscaleA : r • A ⊆ A := hscale_inner.trans houter
  have hAmeas : MeasurableSet A := measurableSet_linearRadialSet tau eps
  have hscaleMeas : MeasurableSet (r • A) :=
    hAmeas.const_smul_of_ne_zero (ne_of_gt hr)
  have hball : A ⊆ Metric.closedBall (0 : E4) (3 / 2) :=
    linearRadialSet_subset_closedBall_three_halves hM hbound heM
  have hballfin : volume (Metric.closedBall (0 : E4) (3 / 2)) ≠ ⊤ :=
    (isCompact_closedBall (0 : E4) (3 / 2)).measure_ne_top
  have hAfin : volume A ≠ ⊤ :=
    measure_ne_top_of_subset hball hballfin
  have hsdiff_subset : A \ B ⊆ A \ (r • A) := by
    intro x hx
    exact ⟨hx.1, fun hs => hx.2 (hscale_inner hs)⟩
  have hsdiffFin : volume (A \ (r • A)) ≠ ⊤ :=
    measure_ne_top_of_subset sdiff_subset hAfin
  have hmeasure_sdiff :
      volume.real (A \ (r • A)) =
        (1 - r^4) * volume.real A := by
    have hadd := measureReal_inter_add_sdiff
      (μ := volume) (s := A) (t := r • A) hscaleMeas hAfin
    have hinter : A ∩ (r • A) = r • A := inter_eq_right.mpr hscaleA
    rw [hinter, volumeReal_smul_E4 hr0 A hAfin] at hadd
    nlinarith
  have hdelta0 : 0 ≤ 2 * D * eps^2 := by positivity
  have hdelta1 : 2 * D * eps^2 ≤ 1 := le_of_lt hdelta
  have hpoly : 1 - r^4 ≤ 8 * D * eps^2 := by
    dsimp [r]
    have := one_sub_one_sub_pow_four_le hdelta0 hdelta1
    nlinarith
  have hAvol : volume.real A ≤
      volume.real (Metric.closedBall (0 : E4) (3 / 2)) :=
    measureReal_mono hball hballfin
  have hnonneg : 0 ≤ 1 - r^4 := by
    have hrpow : r^4 ≤ 1 := pow_le_one₀ (le_of_lt hr) hr1
    linarith
  have hvolbound : volume.real (A \ (r • A)) ≤
      8 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2 := by
    rw [hmeasure_sdiff]
    have h2 := mul_le_mul_of_nonneg_left hAvol hnonneg
    calc
      (1 - r^4) * volume.real A
          ≤ (1 - r^4) * volume.real (Metric.closedBall (0 : E4) (3 / 2)) := h2
      _ ≤ (8 * D * eps^2) *
          volume.real (Metric.closedBall (0 : E4) (3 / 2)) :=
            mul_le_mul_of_nonneg_right hpoly measureReal_nonneg
      _ = 8 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2 := by ring
  rw [symmDiff_comm, symmDiff_eq_sdiff_of_subset houter]
  exact (measureReal_mono hsdiff_subset hsdiffFin).trans hvolbound
end SoberonConvexBody
