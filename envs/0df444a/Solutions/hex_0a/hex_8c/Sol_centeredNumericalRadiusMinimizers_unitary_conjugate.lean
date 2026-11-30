-- Prove2me | solution 1 for centeredNumericalRadiusMinimizers_unitary_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:14:18.041944+00:00
-- url     : https://prove2.me/submissions/348d56ad-118e-4615-b8d2-e87cf3701b42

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
import Theorems.hex_2f.hex_4c.Thm_centeredNumericalRadiusMinimizers_zero
import Theorems.hex_41.hex_2a.Thm_centeredNumericalRadiusMinimizers_smul_one
import Theorems.hex_d4.hex_c5.Thm_mem_numericalRange
import Theorems.hex_25.hex_e5.Thm_numericalRadiusSeminorm_apply
import Theorems.hex_ba.hex_94.Thm_numericalRadius_adjoint
import Theorems.hex_4e.hex_1b.Thm_numericalRadius_neg
import Theorems.hex_9d.hex_18.Thm_numericalRadius_unitary_conjugate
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
attribute [local simp] centeredNumericalRadiusMinimizers_zero
attribute [local simp] centeredNumericalRadiusMinimizers_smul_one

set_option autoImplicit false
open Filter
open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Nontrivial E]
omit [Nontrivial E]
theorem _root_.solution [CompleteSpace E]
    (A U : E →L[ℂ] E) (hU : U ∈ unitary (E →L[ℂ] E)) :
    centeredNumericalRadiusMinimizers (U† * A * U) =
      centeredNumericalRadiusMinimizers A := by
  have hcenter (c : ℂ) :
      U† * A * U - c • 1 = U† * (A - c • 1) * U := by
    rw [mul_sub, sub_mul]
    congr 1
    rw [mul_smul_comm, smul_mul_assoc, mul_one]
    change c • 1 = c • (star U * U)
    rw [Unitary.star_mul_self_of_mem hU]
  have hradius (c : ℂ) :
      numericalRadius (U† * A * U - c • 1) =
        numericalRadius (A - c • 1) := by
    rw [hcenter]
    exact numericalRadius_unitary_conjugate (A - c • 1) U hU
  ext c
  constructor
  · intro hc d
    have h := hc d
    rwa [hradius c, hradius d] at h
  · intro hc d
    have h := hc d
    rwa [hradius c, hradius d]
