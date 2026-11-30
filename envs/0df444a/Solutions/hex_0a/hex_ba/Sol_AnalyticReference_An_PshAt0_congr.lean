-- Prove2me | solution 1 for AnalyticReference.An.PshAt0.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:51:47.805323+00:00
-- url     : https://prove2.me/submissions/beb1ca21-84d0-4657-badb-85699265159c

import Definitions.hex_52.hex_e6.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0Logdet
import Definitions.hex_0a.hex_9c.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0LogNorm
import Theorems.hex_7b.hex_d1.Thm_AnalyticReference_An_H_pcongr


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
open ReciprocityTheory.AnForm GlobalTheory.CompanionTheory.Ar Filter Topology
variable {n a : ℕ} {f g : (Fin n → ℂ) → ℝ}
namespace AnalyticReference.An
namespace PshAt0
theorem _root_.solution (hf : PshAt0 f) (h : g =ᶠ[𝓝 0] f) : PshAt0 g :=
  H.pcongr hf h
end PshAt0
end AnalyticReference.An
