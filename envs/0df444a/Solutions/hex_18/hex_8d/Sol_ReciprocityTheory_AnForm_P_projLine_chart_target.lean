-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.projLine_chart_target
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:53:28.52281+00:00
-- url     : https://prove2.me/submissions/882edaee-d5fc-4e2a-82c3-b717f8ea37d5

import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Theorems.hex_88.hex_29.Thm_ReciprocityTheory_AnForm_M_projLineAtlas_chart0
import Theorems.hex_38.hex_e2.Thm_ReciprocityTheory_AnForm_M_projLineAtlas_chart1
import Theorems.hex_2d.hex_78.Thm_ReciprocityTheory_AnForm_M_projLineChart0_target
import Theorems.hex_1c.hex_88.Thm_ReciprocityTheory_AnForm_M_projLineChart1_target
import Theorems.hex_22.hex_6a.Thm_ReciprocityTheory_AnForm_P_finset_fin_two_eq_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution (j : Fin 2) : (p1.chart j).target = Set.univ := by
  rcases finset_fin_two_eq_cases j with rfl | rfl
  · rw [projLineAtlas_chart0]; exact projLineChart0_target
  · rw [projLineAtlas_chart1]; exact projLineChart1_target
end ReciprocityTheory.AnForm.P
