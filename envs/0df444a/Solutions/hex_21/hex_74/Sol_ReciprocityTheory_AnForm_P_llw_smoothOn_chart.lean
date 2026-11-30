-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.llw_smoothOn_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:42.657669+00:00
-- url     : https://prove2.me/submissions/9fdffb41-6eea-404e-af19-107b5f8f0ecb

import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Theorems.hex_43.hex_3d.Thm_ReciprocityTheory_AnForm_P_chartV_iff
import Theorems.hex_eb.hex_a8.Thm_ReciprocityTheory_AnForm_P_contDiffOn_llwChart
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
theorem _root_.solution (j : Fin 2) :
    ContDiffOn ℝ ∞ (llw ∘ (p1.chart j).symm)
      ((p1.chart j).target ∩ (p1.chart j).symm ⁻¹' (bdry projectiveLinePairSection)ᶜ) := by
  have hs : (p1.chart j).target ∩ (p1.chart j).symm ⁻¹' (bdry projectiveLinePairSection)ᶜ =
      {w | j = 1 → w 0 ≠ 0} := Set.ext fun w => chartV_iff j w
  rw [hs]
  exact (contDiffOn_llwChart j).congr (fun w hw => projectiveLineLogLog_chart j w hw)
end ReciprocityTheory.AnForm.P
