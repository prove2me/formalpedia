-- Prove2me | solution 1 for AnalyticReference.An.H.tame_log_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:55:20.764574+00:00
-- url     : https://prove2.me/submissions/e5b35b90-1da5-490d-9d48-e607a8172f3d

import Definitions.hex_f1.hex_23.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogNorm
import Theorems.hex_e9.hex_47.Thm_AnalyticReference_An_H_tame_of_smooth
import Theorems.hex_76.hex_fb.Thm_AnalyticReference_An_H_contDiffAt_log_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An AnalyticReference.An.H
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar Filter Topology
variable {n a : ℕ} {f g : (Fin n → ℂ) → ℝ}
namespace AnalyticReference.An.H
theorem _root_.solution (a : ℕ) {F : (Fin n → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) (h0 : F 0 ≠ 0) :
    Tame a fun t => Real.log ‖F t‖ := by
  refine tame_of_smooth a ?_
  filter_upwards [hF.eventually_analyticAt, hF.continuousAt.eventually_ne h0] with t h1 h2
  exact contDiffAt_log_norm h1 h2
end AnalyticReference.An.H
