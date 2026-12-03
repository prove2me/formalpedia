-- Prove2me | solution 1 for PositivityTheory.Xgp.t_top_flh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:31:33.523633+00:00
-- url     : https://prove2.me/submissions/e7ffe1f4-5984-405c-bdd6-6cb02790c314

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_64.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FormPolyIsHomogeneousAndEval
import Definitions.hex_b1.hex_c0.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsBlockMapOmitV
import Definitions.hex_2e.hex_53.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_FlHeightNonnegDominant
import Definitions.hex_1d.hex_68.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XTopFlh
import Theorems.hex_b1.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_PB_formPoly_isHomogeneous_and_eval
import Theorems.hex_ab.hex_62.Thm_PositivityTheory_Xgp_block_hermitian_pullback_flHeight_nonneg_dominant
import Theorems.hex_1c.hex_b0.Thm_PositivityTheory_Xgp_block_hermitian_pullback_flZero_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
namespace PositivityTheory.Xgp
theorem _root_.solution : FlagHeight := by
  intro hI II hII Ψ _ _ _ N hN
  exact ⟨(GlobalTheory.CompanionTheory.Ar.PB.formPoly_isHomogeneous_and_eval _ _ _).1, PositivityTheory.Xgp.block_hermitian_pullback.flZero_main hI II hII Ψ N hN,
    PositivityTheory.Xgp.block_hermitian_pullback.flHeight_nonneg_dominant hI II hII Ψ N hN⟩
end PositivityTheory.Xgp
