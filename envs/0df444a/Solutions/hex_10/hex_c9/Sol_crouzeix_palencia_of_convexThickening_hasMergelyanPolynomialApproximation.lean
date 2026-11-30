-- Prove2me | solution 1 for crouzeix_palencia_of_convexThickening_hasMergelyanPolynomialApproximation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:32:08.311265+00:00
-- url     : https://prove2.me/submissions/2250b45c-514c-4994-a374-f07182fd8e32

import Definitions.hex_ff.hex_7b.Def_Operator_Crouzeix_ResolventContourHomotopy
import Definitions.hex_37.hex_35.Def_Operator_Crouzeix_PalenciaSmoothApproximation
import Definitions.hex_b2.hex_d1.Def_Operator_Crouzeix_PolynomialCauchyFromResolventMass
import Definitions.hex_8e.hex_87.Def_Operator_Crouzeix_ResolventCauchyKernel
import Definitions.hex_67.hex_56.Def_Operator_Crouzeix_ScalarCompanionBoundaryMeasureMass
import Definitions.hex_68.hex_3f.Def_Operator_Crouzeix_ScalarCompanionRadialAssembly
import Definitions.hex_13.hex_25.Def_Operator_Crouzeix_SmoothJordanExhaustion
import Theorems.hex_28.hex_d3.Thm_crouzeix_palencia_of_strictNestedSmoothJordanExhaustion_canonicalOrientation_hasMergelyanPolynomialApproximation
import Theorems.hex_4d.hex_d9.Thm_norm_le_of_mem_numericalRange


set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped InnerProductSpace Interval Real
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
theorem _root_.solution
    (A : E →L[ℂ] E) (Omega : ℕ → SmoothJordanDomain)
    (hcarrier : ∀ n, (Omega n).carrier =
      convexThickeningApprox (closure (numericalRange A)) n)
    (hmergelyan : ∀ n,
      (Omega n).HasMergelyanPolynomialApproximation) :
    IsKPolynomialSpectralSet A (1 + Real.sqrt 2)
      (closure (numericalRange A)) := by
  have hcompact : IsCompact (closure (numericalRange A)) := by
    have hbounded : Bornology.IsBounded (numericalRange A) :=
      Metric.isBounded_closedBall.subset (fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact norm_le_of_mem_numericalRange A hz)
    exact hbounded.isCompact_closure
  let exhaustion :=
    StrictNestedSmoothJordanExhaustion.ofConvexThickening
      (closure (numericalRange A)) hcompact Omega hcarrier
  apply
    crouzeix_palencia_of_strictNestedSmoothJordanExhaustion_canonicalOrientation_hasMergelyanPolynomialApproximation
      A exhaustion
  intro n
  change (Omega n).HasMergelyanPolynomialApproximation
  exact hmergelyan n
