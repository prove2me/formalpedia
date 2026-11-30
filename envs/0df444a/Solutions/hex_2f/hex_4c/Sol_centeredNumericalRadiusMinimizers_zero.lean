-- Prove2me | solution 1 for centeredNumericalRadiusMinimizers_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:12:19.911653+00:00
-- url     : https://prove2.me/submissions/72bb4b77-007d-4f87-8af5-4d9f5762d2b4

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Definitions.hex_48.hex_58.Def_Operator_NumericalRange_Affine
import Definitions.hex_84.hex_20.Def_Operator_NumericalRange_RadiusAdjoint
import Definitions.hex_47.hex_e9.Def_Operator_NumericalRange_RadiusAffine
import Theorems.hex_00.hex_07.Thm_numericalRadius_one
import Theorems.hex_ec.hex_1f.Thm_numericalRadius_smul_one
import Theorems.hex_22.hex_b1.Thm_centeredNumericalRadiusMinimizers_neg
import Theorems.hex_d4.hex_c5.Thm_mem_numericalRange
import Theorems.hex_25.hex_e5.Thm_numericalRadiusSeminorm_apply
import Theorems.hex_ba.hex_94.Thm_numericalRadius_adjoint
import Theorems.hex_4e.hex_1b.Thm_numericalRadius_neg
import Theorems.hex_bb.hex_d4.Thm_numericalRadius_nonneg
import Theorems.hex_50.hex_fe.Thm_numericalRange_scalar
import Theorems.hex_fb.hex_77.Thm_numericalRange_zero
attribute [local simp] mem_numericalRange
attribute [local simp] numericalRadiusSeminorm_apply
attribute [local simp] numericalRadius_adjoint
attribute [local simp] numericalRadius_neg
attribute [local simp] numericalRange_scalar
attribute [local simp] numericalRange_zero


attribute [local simp] numericalRadius_one
attribute [local simp] numericalRadius_smul_one
attribute [local simp] centeredNumericalRadiusMinimizers_neg

set_option autoImplicit false
open Filter
open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Nontrivial E]
theorem _root_.solution :
    centeredNumericalRadiusMinimizers (0 : E →L[ℂ] E) = {0} := by
  ext c
  rw [Set.mem_singleton_iff]
  constructor
  · intro hc
    have h := hc 0
    have hc0 : ‖c‖ ≤ 0 := by
      simpa only [zero_smul, sub_zero, numericalRadius_zero, zero_sub,
        numericalRadius_neg, numericalRadius_smul_one] using h
    exact norm_eq_zero.mp (le_antisymm hc0 (norm_nonneg c))
  · rintro rfl
    intro d
    simpa only [zero_smul, sub_zero, numericalRadius_zero] using
      numericalRadius_nonneg (0 - d • (1 : E →L[ℂ] E))
