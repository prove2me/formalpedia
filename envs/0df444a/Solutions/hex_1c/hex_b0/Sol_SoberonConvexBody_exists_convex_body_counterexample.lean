-- Prove2me | solution 1 for SoberonConvexBody.exists_convex_body_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:27:41.110858+00:00
-- url     : https://prove2.me/submissions/fa59ae4e-0291-4b5e-ba59-85741bdea9db

import Mathlib
import Definitions.hex_5d.hex_21.Def_SoberonConvexBody_SupportExpansion
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_30.hex_c9.Def_SoberonConvexBody_Main
import Theorems.hex_19.hex_b7.Thm_SoberonConvexBody_equipartitionWalsh_of_equalCellMasses
import Theorems.hex_a9.hex_5e.Thm_SoberonConvexBody_no_equipartitionWalsh_of_expansion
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
import Theorems.hex_85.hex_90.Thm_SoberonConvexBody_Tensors_exists_tau_obstruction_nonzero
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
import Theorems.hex_f8.hex_34.Thm_SoberonConvexBody_angularPerturbation_zero
import Theorems.hex_a9.hex_65.Thm_SoberonConvexBody_direction_zero
import Theorems.hex_fc.hex_9c.Thm_SoberonConvexBody_highWalsh_support_quadratic_expansion
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
import Theorems.hex_52.hex_28.Thm_SoberonConvexBody_supportBody_is_convexBody
import Theorems.hex_97.hex_1d.Thm_SoberonConvexBody_uniform_scaled_obstruction_lower_bound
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
attribute [local simp] SoberonConvexBody.angularPerturbation_zero
attribute [local simp] SoberonConvexBody.direction_zero
attribute [local simp] SoberonConvexBody.radialMeasure_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
namespace SoberonConvexBody
theorem _root_.solution :
    ∃ K : ConvexBody E4,
      (interior (K : Set E4)).Nonempty ∧ NoEquipartition (K : Set E4) := by
  rcases Tensors.exists_tau_obstruction_nonzero with ⟨tau, htau, hnz⟩
  rcases uniform_scaled_obstruction_lower_bound hnz with ⟨m, hm, hbound⟩
  rcases highWalsh_support_quadratic_expansion tau with
    ⟨epsA, C, hepsA, hC, hexp⟩
  rcases supportBody_is_convexBody tau with ⟨epsK, hepsK, hK⟩
  let eps : ℝ := min (min (epsA / 2) (epsK / 2)) (m / (2 * C))
  have heps_pos : 0 < eps := by
    dsimp [eps]
    positivity
  have heps_ne : eps ≠ 0 := ne_of_gt heps_pos
  have habs : |eps| = eps := abs_of_pos heps_pos
  have hA : |eps| < epsA := by
    rw [habs]
    dsimp [eps]
    have hle1 : min (min (epsA / 2) (epsK / 2)) (m / (2 * C)) ≤
        min (epsA / 2) (epsK / 2) := min_le_left _ _
    have hle2 : min (epsA / 2) (epsK / 2) ≤ epsA / 2 := min_le_left _ _
    linarith
  have hKsmall : |eps| < epsK := by
    rw [habs]
    dsimp [eps]
    have hle1 : min (min (epsA / 2) (epsK / 2)) (m / (2 * C)) ≤
        min (epsA / 2) (epsK / 2) := min_le_left _ _
    have hle2 : min (epsA / 2) (epsK / 2) ≤ epsK / 2 := min_le_right _ _
    linarith
  have hnum : C * |eps| < m := by
    rw [habs]
    dsimp [eps]
    have hle : min (min (epsA / 2) (epsK / 2)) (m / (2 * C)) ≤
        m / (2 * C) := min_le_right _ _
    have hC0 : C ≠ 0 := ne_of_gt hC
    calc
      C * min (min (epsA / 2) (epsK / 2)) (m / (2 * C))
          ≤ C * (m / (2 * C)) := mul_le_mul_of_nonneg_left hle (le_of_lt hC)
      _ = m / 2 := by field_simp [hC0]
      _ < m := by linarith
  rcases hK eps hKsmall with ⟨K, hKset, hinterior⟩
  refine ⟨K, hinterior, ?_⟩
  intro c hunit hcells
  have hKfinite : volume (K : Set E4) < ⊤ := K.isCompact.measure_lt_top
  let : Fact (volume (K : Set E4) < ⊤) := ⟨hKfinite⟩
  let : IsFiniteMeasure (volume.restrict (K : Set E4)) :=
    MeasureTheory.Restrict.isFiniteMeasure volume
  have hwalshK : EquipartitionWalsh (volume.restrict (K : Set E4)) c :=
    equipartitionWalsh_of_equalCellMasses _ c hcells
  have hNo := no_equipartitionWalsh_of_expansion
    (μ := supportMeasure tau eps) (tau := tau) (eps := eps) (C := C) (m := m)
    heps_ne hC hm hbound
    (by
      intro c' hu hl
      exact hexp eps c' hA hu hl)
    hnum c hunit
  apply hNo
  simpa [supportMeasure, hKset] using hwalshK
end SoberonConvexBody
