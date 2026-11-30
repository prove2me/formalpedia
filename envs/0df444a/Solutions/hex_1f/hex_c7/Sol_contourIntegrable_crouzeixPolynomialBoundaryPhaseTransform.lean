-- Prove2me | solution 1 for contourIntegrable_crouzeixPolynomialBoundaryPhaseTransform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:12:03.670678+00:00
-- url     : https://prove2.me/submissions/9165e712-4a66-40c2-8feb-f018e4e5a8ad

import Definitions.hex_22.hex_fc.Def_Operator_Crouzeix_ProductBase
import Definitions.hex_6d.hex_2d.Def_Operator_Crouzeix_ScalarCompanionDecay
import Definitions.hex_1f.hex_29.Def_Operator_Crouzeix_ScalarCompanionPlemelj
import Definitions.hex_57.hex_80.Def_Operator_Crouzeix_ScalarCompanionPlemeljBound
import Theorems.hex_2a.hex_99.Thm_contourIntegrable_crouzeixPolynomialScalarCompanionRegularized_self
import Theorems.hex_24.hex_2e.Thm_crouzeixPolynomialScalarCompanionBoundaryValue_zero
import Theorems.hex_80.hex_1c.Thm_crouzeixPolynomialScalarCompanionDeriv_zero
import Theorems.hex_64.hex_91.Thm_crouzeixPolynomialScalarCompanionRegularized_zero
import Theorems.hex_ff.hex_60.Thm_crouzeixPolynomialScalarCompanion_zero
import Theorems.hex_d4.hex_c5.Thm_mem_numericalRange
attribute [local simp] crouzeixPolynomialScalarCompanionBoundaryValue_zero
attribute [local simp] crouzeixPolynomialScalarCompanionDeriv_zero
attribute [local simp] crouzeixPolynomialScalarCompanionRegularized_zero
attribute [local simp] crouzeixPolynomialScalarCompanion_zero
attribute [local simp] mem_numericalRange



set_option autoImplicit false
open Complex Set
open scoped Interval Real
theorem _root_.solution
    (Omega : SmoothJordanDomain) (xi : ℂ) (q : Polynomial ℂ) :
    ContourIntegrable
      (fun sigma ↦
        star (sigma - xi) * star (Polynomial.eval sigma q) *
          (sigma - xi)⁻¹)
      Omega.boundaryParam := by
  have h :=
    contourIntegrable_crouzeixPolynomialScalarCompanionRegularized_self
      Omega ((Polynomial.X - Polynomial.C xi) * q) xi
  have hfun :
      (fun sigma ↦
        (star (Polynomial.eval sigma
              ((Polynomial.X - Polynomial.C xi) * q)) -
            star (Polynomial.eval xi
              ((Polynomial.X - Polynomial.C xi) * q))) *
          (sigma - xi)⁻¹) =
        fun sigma ↦
          star (sigma - xi) * star (Polynomial.eval sigma q) *
            (sigma - xi)⁻¹ := by
    funext sigma
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, star_zero, sub_zero, star_mul]
    ring
  rw [hfun] at h
  exact h
