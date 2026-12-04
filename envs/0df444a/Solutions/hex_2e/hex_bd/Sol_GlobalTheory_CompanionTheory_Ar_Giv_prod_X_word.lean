-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.prod_X_word
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:35:51.325637+00:00
-- url     : https://prove2.me/submissions/304fe347-bbf5-4311-b8a4-996314718b32

import Mathlib
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_b0.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPushDown
import Definitions.hex_ea.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotLtLtOfMemMinimalPrimes
import Definitions.hex_4a.hex_08.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreePolynomialEvalStatement
import Definitions.hex_eb.hex_98.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPointsIntegralProductFormula
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
variable {σ : Type} [Fintype σ] [DecidableEq σ]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {R : Type} [CommRing R] {n : ℕ} (w : Fin n → σ) :
    ∏ j, (X (w j) : MvPolynomial σ R) = monomial (∑ j, Finsupp.single (w j) 1) 1 :=
  (monomial_sum_one _ _).symm
end GlobalTheory.CompanionTheory.Ar.Giv
