-- Prove2me | solution 1 for PositivityTheory.Xgn.QuotientUniformizationCharts.evC_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T23:02:42.236862+00:00
-- url     : https://prove2.me/submissions/95b55b5c-951d-4383-b934-bd01fca74f0b

import Mathlib
import Definitions.hex_52.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbBound
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
import Definitions.hex_43.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProject
import Definitions.hex_35.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinCoordsArithVarStatement
import Definitions.hex_16.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTorusStableSncChartsStatement
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_56.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsArithVarOfBlockAlgebraicStatement
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_06.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Assembly
import Definitions.hex_54.hex_c5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_QuotientUniformizationCharts
import Theorems.hex_19.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptIn_Intr_evC_eq_aeval


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif Metric
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.QuotientUniformizationCharts
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
namespace PositivityTheory.Xgn.QuotientUniformizationCharts
theorem _root_.solution (w : (Σ k, J k) → ℂ) (f : MRing J) : evC w f = aeval w f := evC_eq_aeval w f
end PositivityTheory.Xgn.QuotientUniformizationCharts
