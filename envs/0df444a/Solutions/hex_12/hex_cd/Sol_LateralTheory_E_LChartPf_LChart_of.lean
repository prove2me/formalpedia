-- Prove2me | solution 1 for LateralTheory.E.LChartPf.LChart_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:09:44.536052+00:00
-- url     : https://prove2.me/submissions/1b8b4f4d-53a7-405f-a3e1-ce5cd0b5e3e7

import Definitions.hex_bd.hex_28.Def_Development_EtaleCohomology_EtaleSheaves_LEtaleLiftPf
import Definitions.hex_96.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LChartPf
import Theorems.hex_ba.hex_00.Thm_LateralTheory_E_LChartPf_isStandardEtale_of_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LChartPf
namespace LateralTheory.E.LChartPf
theorem _root_.solution (h1 : LIdemLift) (h2 : LSurjChart) : LateralTheory.E.LEtaleLiftPf.LChart := by
  intro A _ I _ A' _ _ _ φ
  obtain ⟨g, hg, hs⟩ := h2 A I HenselianRing.jac (h1 A I) A' φ
  exact ⟨g, hg, isStandardEtale_of_surjective A A' g hs⟩
end LateralTheory.E.LChartPf
