-- Prove2me | solution 1 for GlobalTheory.ChernCalc.contDiffOn_holoMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:03:46.000618+00:00
-- url     : https://prove2.me/submissions/834aa113-e174-48e9-9fb3-b22ad9b3dbae

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_29.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameEventuallyFrameNearComplexPointStatement
import Definitions.hex_a0.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePowerPullbackHolomorphicStatement
import Definitions.hex_51.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTransgressionFormsFrameInvariantStatement
import Definitions.hex_94.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlaggedBundleMetricSmoothUnitEtaleChartStatement
import Definitions.hex_7c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VarietyComplexPointsMapIsHolomorphicStatement
import Definitions.hex_6d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PulledBackGramMatricesIndependentOfFrameStatement
import Definitions.hex_e1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHolomorphicUnitMatrixAtRationalMatrixValuesStatement
import Definitions.hex_1f.hex_02.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_HoloSmooth
import Definitions.hex_2a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormsPullbackMetricFlagRefinement
import Theorems.hex_2f.hex_8f.Thm_GlobalTheory_SCV_contDiffOn_of_differentiableOn
import Theorems.hex_3f.hex_6d.Thm_GlobalTheory_ThetaFn_IsFnAt_differentiable
import Theorems.hex_b2.hex_0e.Thm_GlobalTheory_ThetaFn_IsFnT_differentiable
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_64.hex_1e.Thm_ReciprocityTheory_L2DbarEstimates_contDiffOn_of_differentiableOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
open GlobalTheory GlobalTheory.ChernCalc
namespace GlobalTheory.ChernCalc
theorem _root_.solution {n d : ℕ} {U : Set (V n)} (hU : IsOpen U) {p : V n → V d}
    (hp : DifferentiableOn ℂ p U) : ContDiffOn ℂ ∞ p U := by
  rw [contDiffOn_piLp]
  intro i
  exact ReciprocityTheory.L2DbarEstimates.contDiffOn_of_differentiableOn n _ U hU
    ((EuclideanSpace.proj i : V d →L[ℂ] ℂ).differentiable.comp_differentiableOn hp)
end GlobalTheory.ChernCalc
