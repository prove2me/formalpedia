-- Prove2me | Definitions.hex_7c.hex_59.Def_Operator_Crouzeix_SmoothSupportDomain
-- name    : Operator_Crouzeix_SmoothSupportDomain
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T14:41:39.642662+00:00
-- url     : https://prove2.me/theorems/7c59b57a-2efc-4f34-a9ec-d1420dc91f3c
-- title:
--   Smooth Support Domain
-- statement:
--   Definitions and structural lemmas for Smooth Support Domain, from Ezzeri Esa (savarin/lean-operator-theory; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Crouzeix-Palencia theorem, von Neumann inequality, and unitary power dilation development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/savarin/lean-operator-theory/blob/6f90bb7e6b056b54f56005e0416d77d6d7c2a478/Operator/Crouzeix/SmoothSupportDomain.lean

import Definitions.hex_21.hex_7e.Def_Operator_Crouzeix_SmoothSupportCurveRange
import Definitions.hex_6d.hex_82.Def_Operator_Crouzeix_SmoothSupportEnvelopeTight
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
import Theorems.hex_53.hex_1a.Thm_contDiff_polytopeRoundedSupport
import Theorems.hex_5d.hex_12.Thm_contDiff_polytopeRoundedSupportCurve
import Theorems.hex_05.hex_d1.Thm_crouzeixPolynomialBoundaryPhaseTransform_zero
import Theorems.hex_24.hex_2e.Thm_crouzeixPolynomialScalarCompanionBoundaryValue_zero
import Theorems.hex_80.hex_1c.Thm_crouzeixPolynomialScalarCompanionDeriv_zero
import Theorems.hex_64.hex_91.Thm_crouzeixPolynomialScalarCompanionRegularized_zero
import Theorems.hex_ff.hex_60.Thm_crouzeixPolynomialScalarCompanion_zero
import Theorems.hex_f6.hex_6b.Thm_injOn_smoothSupportCurve_Ico
import Theorems.hex_54.hex_d0.Thm_isOpen_smoothSupportOpenEnvelope
import Theorems.hex_d4.hex_c5.Thm_mem_numericalRange
import Theorems.hex_71.hex_8d.Thm_periodic_polytopeRoundedSupport
import Theorems.hex_e5.hex_21.Thm_periodic_polytopeRoundedSupportCurve
import Theorems.hex_80.hex_2f.Thm_polytopeRoundedSupportCurve_regular
import Theorems.hex_8f.hex_e1.Thm_polytopeRoundedSupport_add_deriv_deriv_pos
import Theorems.hex_d9.hex_0a.Thm_range_polytopeRoundedSupportCurve_eq_frontier
import Theorems.hex_e2.hex_7a.Thm_smoothSupportDirectionalLinearMap_apply
import Theorems.hex_7d.hex_47.Thm_strictConvex_smoothSupportOpenEnvelope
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
attribute [local simp] smoothSupportDirectionalLinearMap_apply


set_option autoImplicit false
open Complex Metric Set
open scoped ContDiff InnerProductSpace
noncomputable def polytopeRoundedSupportDomainOfRange
    {u : Finset ℂ} (hu : u.Nonempty) {delta rho : ℝ}
    (hdelta : 0 < delta) (hrho : 0 < rho)
    (hrange : Set.range (polytopeRoundedSupportCurve u delta rho) =
      frontier (smoothSupportOpenEnvelope
        (polytopeRoundedSupport u delta rho))) :
    SmoothJordanDomain where
  carrier := smoothSupportOpenEnvelope
    (polytopeRoundedSupport u delta rho)
  isOpen_carrier := isOpen_smoothSupportOpenEnvelope _
  strictConvex_carrier := strictConvex_smoothSupportOpenEnvelope _
  boundaryParam := polytopeRoundedSupportCurve u delta rho
  boundaryParam_periodic :=
    periodic_polytopeRoundedSupportCurve u delta rho
  boundaryParam_contDiff :=
    contDiff_polytopeRoundedSupportCurve hu delta rho
  boundaryParam_range := hrange
  boundaryParam_injOn := by
    unfold polytopeRoundedSupportCurve
    simpa only [zero_add] using
      injOn_smoothSupportCurve_Ico
        (contDiff_polytopeRoundedSupport hu delta rho)
        (periodic_polytopeRoundedSupport u delta rho)
        (fun theta => by
          unfold smoothSupportCurvatureRadius
          exact polytopeRoundedSupport_add_deriv_deriv_pos
            hu hdelta hrho theta)
        0
  boundaryParam_regular :=
    polytopeRoundedSupportCurve_regular hu hdelta hrho
noncomputable def polytopeRoundedSupportDomain
    {u : Finset ℂ} (hu : u.Nonempty) {delta rho : ℝ}
    (hdelta : 0 < delta) (hrho : 0 < rho) :
    SmoothJordanDomain :=
  polytopeRoundedSupportDomainOfRange hu hdelta hrho
    (range_polytopeRoundedSupportCurve_eq_frontier hu hdelta hrho)
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]


