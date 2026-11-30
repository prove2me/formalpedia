-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.llT_chart_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:53:10.15965+00:00
-- url     : https://prove2.me/submissions/8d409071-d231-428a-9683-1e6a49f22953

import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Theorems.hex_3a.hex_63.Thm_ReciprocityTheory_AnForm_P_llT_ne
import Theorems.hex_32.hex_9c.Thm_ReciprocityTheory_AnForm_P_chart_symm_ne_infty
import Theorems.hex_85.hex_69.Thm_ReciprocityTheory_AnForm_P_projectiveLineLogLog_chart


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
theorem _root_.solution (t : ℝ) (j : Fin 2) (w : Fin 1 → ℂ) (hw : j = 1 → w 0 ≠ 0) :
    llT t ((p1.chart j).symm w) = ReciprocityTheory.AnForm.A.regMax (epsT 1 t)
      ![-Real.log (Real.exp 1 + 2 * fsGk j (fsQ w)), -Real.log (Real.log (1 / t))] := by
  rw [llT_ne t ((chart_symm_ne_infty j w).2 hw), projectiveLineLogLog_chart j w hw]
end ReciprocityTheory.AnForm.P
