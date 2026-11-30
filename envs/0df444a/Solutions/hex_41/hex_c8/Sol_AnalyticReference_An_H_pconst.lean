-- Prove2me | solution 1 for AnalyticReference.An.H.pconst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:22:34.551136+00:00
-- url     : https://prove2.me/submissions/445df637-6168-4a2a-b7ad-7c94b41b8272

import Definitions.hex_f1.hex_23.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogNorm
import Theorems.hex_14.hex_a3.Thm_AnalyticReference_An_H_levi_const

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
theorem _root_.solution (d : ℝ) : PshAt0 fun _ : Fin n → ℂ => d := ⟨contDiffAt_const, fun w => (levi_const d 0 w).ge⟩
end AnalyticReference.An.H
