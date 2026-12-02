-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.LineModel.sysFlag_uniformised
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:26:15.536038+00:00
-- url     : https://prove2.me/submissions/43a1fce6-49a3-4b2a-83f2-af80311d67c1

import Mathlib
import Definitions.hex_38.hex_06.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineLogLogRegularized
import Definitions.hex_7d.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLinePartitionContinuousCoe
import Definitions.hex_07.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_IsOpenKappaOpenNeighbourhood
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_68.hex_33.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AffineChartParamCoverProjectiveLine
import Theorems.hex_29.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_immersion_frame
import Theorems.hex_cb.hex_ef.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_chart_flag
import Theorems.hex_79.hex_8e.Thm_ReciprocityTheory_AnForm_P_mem_boundary_projectiveLine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.LineModel
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P MeasureTheory Matrix
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.PB.LineModel
theorem _root_.solution : IsUniformised sysFlag.A sysFlag.open' 2 sysFlag.potH := by
  refine ⟨fun x hx => ?_, ((0 : ℂ) : OnePoint ℂ), fun h => ?_, _, _, chart_flag 0, immersion_frame⟩
  · have hx' : x ≠ OnePoint.infty := fun h => hx ((mem_boundary_projectiveLine x).2 h)
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx'
    exact ⟨_, _, chart_flag z⟩
  · exact OnePoint.coe_ne_infty 0 ((mem_boundary_projectiveLine _).1 h)
end GlobalTheory.CompanionTheory.Ar.PB.LineModel
