-- Prove2me | solution 1 for AnalyticReference.An.one_le_of_exp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:25:38.807809+00:00
-- url     : https://prove2.me/submissions/5b1ae66c-8224-48bd-80c9-6f79ca5321b7

import Definitions.hex_01.hex_eb.Def_Development_WeilBound_CoreStatements_CentralCharts_ExistsPermFirst
import Definitions.hex_4a.hex_6d.Def_Development_WeilBound_CoreStatements_CentralCharts_SmoothOnOfTame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric
variable {n : ℕ} {X : Type} [TopologicalSpace X]
namespace AnalyticReference.An
theorem _root_.solution {r : ℝ} (h : Real.exp 1 ≤ r) : 1 ≤ r ∧ 1 ≤ Real.log r := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hr : 0 < r := by linarith
  exact ⟨le_trans he h, (Real.le_log_iff_exp_le hr).mpr h⟩
end AnalyticReference.An
