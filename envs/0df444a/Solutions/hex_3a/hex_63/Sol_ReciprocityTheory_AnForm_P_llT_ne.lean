-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.llT_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:10:07.054705+00:00
-- url     : https://prove2.me/submissions/ffb513c1-724e-49cc-a8d8-782911b1dd4a

import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Theorems.hex_79.hex_8e.Thm_ReciprocityTheory_AnForm_P_mem_boundary_projectiveLine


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
theorem _root_.solution (t : ℝ) {y : OnePoint ℂ} (hy : y ≠ OnePoint.infty) :
    llT t y = ReciprocityTheory.AnForm.A.regMax (epsT 1 t) ![llw y, -Real.log (Real.log (1 / t))] := by
  rw [llT, if_neg (show ¬ (projectiveLinePairSection y y = 0) from fun h => hy ((mem_boundary_projectiveLine y).1 h))]
end ReciprocityTheory.AnForm.P
