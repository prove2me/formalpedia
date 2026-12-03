-- Prove2me | solution 1 for PositivityTheory.Xgp.nef_curve.samePot_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T23:04:06.937612+00:00
-- url     : https://prove2.me/submissions/df20cc59-0d71-4866-8c5e-f9eed9b12ee3

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_9c.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeGenericOfDegree
import Definitions.hex_c6.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SamePotBlock
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq
import Definitions.hex_03.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralCongrPotentials
import Definitions.hex_72.hex_df.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XResLift
import Definitions.hex_cb.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MultiIsProjVarFOfRatDiv
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_69.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsLinearIndependentOfGenerates
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
import Definitions.hex_2f.hex_b3.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XNefCurve
import Theorems.hex_d6.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_BlockPot_holoOn_comp
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.nef_curve
open GlobalTheory.CompanionTheory.Ar.PB.FA.BlockPot
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {e e' : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace PositivityTheory.Xgp.nef_curve
theorem _root_.solution {A : FinHolAtlas e X} {B : FinHolAtlas e' Y} {h : Y → X} (hh : HoloMap B A h)
    {P Q : LocPot X} (h1 : SamePot A Set.univ P Q) :
    SamePot B Set.univ (P.pullback h hh.1) (Q.pullback h hh.1) := by
  intro x _
  obtain ⟨V, hV, hxV, G, hG, e1⟩ := h1 (h x) (Set.mem_univ _)
  exact ⟨h ⁻¹' V, hV.preimage hh.1, hxV, fun y => G (h y), holoOn_comp hh hG, fun y hy => e1 _ hy⟩
end PositivityTheory.Xgp.nef_curve
