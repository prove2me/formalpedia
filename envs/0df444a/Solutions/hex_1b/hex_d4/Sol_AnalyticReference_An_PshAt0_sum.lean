-- Prove2me | solution 1 for AnalyticReference.An.PshAt0.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:24:07.828035+00:00
-- url     : https://prove2.me/submissions/33903278-b54b-4b2c-a4ff-e9c67f7c30a8

import Definitions.hex_52.hex_e6.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0Logdet
import Definitions.hex_0a.hex_9c.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0LogNorm
import Theorems.hex_40.hex_d9.Thm_AnalyticReference_An_H_psum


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
theorem _root_.solution {ι : Type} (s : Finset ι) {F : ι → (Fin n → ℂ) → ℝ} (h : ∀ i ∈ s, PshAt0 (F i)) :
    PshAt0 fun t => ∑ i ∈ s, F i t :=
  H.psum s h
end PshAt0
end AnalyticReference.An
