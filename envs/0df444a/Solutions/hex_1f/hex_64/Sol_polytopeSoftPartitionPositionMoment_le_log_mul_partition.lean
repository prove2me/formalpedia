-- Prove2me | solution 1 for polytopeSoftPartitionPositionMoment_le_log_mul_partition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:22:25.451455+00:00
-- url     : https://prove2.me/submissions/e5b11159-254b-4328-93ed-ecb378921e2b

import Definitions.hex_9f.hex_df.Def_Operator_Crouzeix_PolytopeSoftSupport
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Definitions.hex_75.hex_0d.Def_Operator_Crouzeix_PolytopeSoftSupportCurvature
import Theorems.hex_ec.hex_48.Thm_SmoothJordanDomain_canonicalOrientation_carrier
import Theorems.hex_28.hex_e5.Thm_SmoothJordanDomain_canonicalOrientation_hasMergelyanPolynomialApproximation_iff
import Theorems.hex_6a.hex_fe.Thm_SmoothJordanDomain_reverseOrientation_boundaryParam
import Theorems.hex_b6.hex_a9.Thm_SmoothJordanDomain_reverseOrientation_carrier
import Theorems.hex_20.hex_32.Thm_SmoothJordanDomain_reverseOrientation_hasMergelyanPolynomialApproximation_iff
import Theorems.hex_5c.hex_fe.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_boundaryParam
import Theorems.hex_b9.hex_05.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_boundaryParam_deriv
import Theorems.hex_6a.hex_7e.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_boundaryParam_outwardNormal
import Theorems.hex_08.hex_23.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_carrier
import Theorems.hex_8f.hex_f6.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_closure_carrier
import Theorems.hex_d5.hex_b7.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_frontier_carrier
import Theorems.hex_05.hex_d1.Thm_crouzeixPolynomialBoundaryPhaseTransform_zero
import Theorems.hex_24.hex_2e.Thm_crouzeixPolynomialScalarCompanionBoundaryValue_zero
import Theorems.hex_80.hex_1c.Thm_crouzeixPolynomialScalarCompanionDeriv_zero
import Theorems.hex_64.hex_91.Thm_crouzeixPolynomialScalarCompanionRegularized_zero
import Theorems.hex_ff.hex_60.Thm_crouzeixPolynomialScalarCompanion_zero
import Theorems.hex_d4.hex_c5.Thm_mem_numericalRange
attribute [local simp] SmoothJordanDomain.canonicalOrientation_carrier
attribute [local simp] SmoothJordanDomain.canonicalOrientation_hasMergelyanPolynomialApproximation_iff
attribute [local simp] SmoothJordanDomain.reverseOrientation_boundaryParam
attribute [local simp] SmoothJordanDomain.reverseOrientation_carrier
attribute [local simp] SmoothJordanDomain.reverseOrientation_hasMergelyanPolynomialApproximation_iff
attribute [local simp] StrictNestedSmoothJordanExhaustion.closedBall_domain_boundaryParam
attribute [local simp] StrictNestedSmoothJordanExhaustion.closedBall_domain_boundaryParam_deriv
attribute [local simp] StrictNestedSmoothJordanExhaustion.closedBall_domain_boundaryParam_outwardNormal
attribute [local simp] StrictNestedSmoothJordanExhaustion.closedBall_domain_carrier
attribute [local simp] StrictNestedSmoothJordanExhaustion.closedBall_domain_closure_carrier
attribute [local simp] StrictNestedSmoothJordanExhaustion.closedBall_domain_frontier_carrier
attribute [local simp] crouzeixPolynomialBoundaryPhaseTransform_zero
attribute [local simp] crouzeixPolynomialScalarCompanionBoundaryValue_zero
attribute [local simp] crouzeixPolynomialScalarCompanionDeriv_zero
attribute [local simp] crouzeixPolynomialScalarCompanionRegularized_zero
attribute [local simp] crouzeixPolynomialScalarCompanion_zero
attribute [local simp] mem_numericalRange



set_option autoImplicit false
open Complex Set
open scoped ContDiff
theorem _root_.solution
    {u : Finset ℂ} (_hu : u.Nonempty) {delta : ℝ} (_hdelta : 0 < delta)
    (theta : ℝ) :
    polytopeSoftPartitionPositionMoment u delta theta ≤
      polytopeSoftPartition u delta theta *
        Real.log (polytopeSoftPartition u delta theta) := by
  have hterm (z : ℂ) (hz : z ∈ u) :
      polytopeDirectionalValue z theta / delta ≤
        Real.log (polytopeSoftPartition u delta theta) := by
    have hsingle : Real.exp
          (polytopeDirectionalValue z theta / delta) ≤
        polytopeSoftPartition u delta theta := by
      unfold polytopeSoftPartition
      exact Finset.single_le_sum
        (f := fun w => Real.exp
          (polytopeDirectionalValue w theta / delta))
        (fun w hw => (Real.exp_pos _).le) hz
    have hlog := Real.log_le_log (Real.exp_pos _) hsingle
    simpa only [Real.log_exp] using hlog
  unfold polytopeSoftPartitionPositionMoment
  calc
    (∑ z ∈ u, Real.exp (polytopeDirectionalValue z theta / delta) *
        (polytopeDirectionalValue z theta / delta)) ≤
        ∑ z ∈ u, Real.exp (polytopeDirectionalValue z theta / delta) *
          Real.log (polytopeSoftPartition u delta theta) := by
      apply Finset.sum_le_sum
      intro z hz
      exact mul_le_mul_of_nonneg_left (hterm z hz) (Real.exp_pos _).le
    _ = polytopeSoftPartition u delta theta *
        Real.log (polytopeSoftPartition u delta theta) := by
      unfold polytopeSoftPartition
      rw [Finset.sum_mul]
