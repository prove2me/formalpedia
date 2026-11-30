-- Prove2me | solution 1 for SmoothJordanDomain.hasMergelyanPolynomialApproximation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:20:15.9374+00:00
-- url     : https://prove2.me/submissions/f3bfa539-d11c-4fea-93ce-33691ee54d64

import Definitions.hex_5f.hex_0b.Def_Operator_Crouzeix_ConvexRungeIntegral
import Definitions.hex_a0.hex_0e.Def_Operator_Crouzeix_SmoothJordanCauchyFormula
import Definitions.hex_13.hex_25.Def_Operator_Crouzeix_SmoothJordanExhaustion
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Definitions.hex_da.hex_38.Def_Operator_Crouzeix_SmoothJordanMergelyan
import Theorems.hex_3b.hex_d4.Thm_SmoothJordanDomain_hasMergelyanPolynomialApproximation_of_cauchyFormula
import Theorems.hex_c3.hex_d9.Thm_SmoothJordanDomain_canonicalNormal_support_all_of_support_at
import Theorems.hex_ec.hex_48.Thm_SmoothJordanDomain_canonicalOrientation_carrier
import Theorems.hex_28.hex_e5.Thm_SmoothJordanDomain_canonicalOrientation_hasMergelyanPolynomialApproximation_iff
import Theorems.hex_d9.hex_9b.Thm_SmoothJordanDomain_exists_oriented_point_canonicalOrientation
import Theorems.hex_42.hex_18.Thm_SmoothJordanDomain_isCompact_closure_of_cauchyKernel_eq_one
import Theorems.hex_6a.hex_fe.Thm_SmoothJordanDomain_reverseOrientation_boundaryParam
import Theorems.hex_b6.hex_a9.Thm_SmoothJordanDomain_reverseOrientation_carrier
import Theorems.hex_20.hex_32.Thm_SmoothJordanDomain_reverseOrientation_hasMergelyanPolynomialApproximation_iff
import Theorems.hex_5c.hex_fe.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_boundaryParam
import Theorems.hex_b9.hex_05.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_boundaryParam_deriv
import Theorems.hex_6a.hex_7e.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_boundaryParam_outwardNormal
import Theorems.hex_08.hex_23.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_carrier
import Theorems.hex_8f.hex_f6.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_closure_carrier
import Theorems.hex_d5.hex_b7.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_frontier_carrier
import Theorems.hex_2d.hex_91.Thm_cauchyFormula_canonicalOrientation
import Theorems.hex_05.hex_d1.Thm_crouzeixPolynomialBoundaryPhaseTransform_zero
import Theorems.hex_24.hex_2e.Thm_crouzeixPolynomialScalarCompanionBoundaryValue_zero
import Theorems.hex_80.hex_1c.Thm_crouzeixPolynomialScalarCompanionDeriv_zero
import Theorems.hex_64.hex_91.Thm_crouzeixPolynomialScalarCompanionRegularized_zero
import Theorems.hex_ff.hex_60.Thm_crouzeixPolynomialScalarCompanion_zero
import Theorems.hex_0b.hex_4d.Thm_crouzeixScalarCauchyKernel_eq_one_of_oriented_carrier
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
open Complex Filter Metric Set
open scoped Interval Real Topology
namespace SmoothJordanDomain
theorem _root_.solution
    (Omega : SmoothJordanDomain) :
    Omega.HasMergelyanPolynomialApproximation := by
  let Psi := Omega.canonicalOrientation
  have hPsi : Psi.HasMergelyanPolynomialApproximation := by
    obtain ⟨c, hc, hc0⟩ := Omega.exists_oriented_point_canonicalOrientation
    have hcside : ∀ t : ℝ,
        ((starRingEnd ℂ) (-I * deriv Psi.boundaryParam t) *
          (c - Psi.boundaryParam t)).re ≤ 0 :=
      Psi.canonicalNormal_support_all_of_support_at c hc 0 hc0
    have hkernel : ∀ z ∈ Psi.carrier,
        crouzeixScalarCauchyKernel Psi z = 1 :=
      crouzeixScalarCauchyKernel_eq_one_of_oriented_carrier
        Psi c hc hcside
    have hcompact : IsCompact (closure Psi.carrier) :=
      Psi.isCompact_closure_of_cauchyKernel_eq_one hkernel
    apply Psi.hasMergelyanPolynomialApproximation_of_cauchyFormula hcompact
    intro f hf z hz
    have hfOmega : DiffContOnCl ℂ f Omega.carrier := by
      simpa only [Psi, SmoothJordanDomain.canonicalOrientation_carrier] using hf
    have hzOmega : z ∈ Omega.carrier := by
      simpa only [Psi, SmoothJordanDomain.canonicalOrientation_carrier] using hz
    change f z = (2 * (Real.pi : ℂ) * I)⁻¹ *
      contourIntegral (fun xi => f xi * (xi - z)⁻¹) Psi.boundaryParam
    exact cauchyFormula_canonicalOrientation Omega hfOmega hzOmega
  exact
    (SmoothJordanDomain.canonicalOrientation_hasMergelyanPolynomialApproximation_iff
      Omega).mp hPsi
end SmoothJordanDomain
