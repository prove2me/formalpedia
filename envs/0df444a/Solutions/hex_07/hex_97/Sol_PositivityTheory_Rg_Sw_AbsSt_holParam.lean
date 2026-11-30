-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.holParam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:46:38.83978+00:00
-- url     : https://prove2.me/submissions/5bc6bd11-98e1-4688-9c72-30f5159e0c6f

import Mathlib
import Definitions.hex_ba.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacOut
import Definitions.hex_29.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HolParam
import Theorems.hex_2a.hex_94.Thm_PositivityTheory_Rg_Sw_AbsSt_HP_hasDerivAt_int
import Theorems.hex_4a.hex_bb.Thm_PositivityTheory_Rg_Sw_AbsSt_HP_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution : HolParam := by
  intro X _ _ _ μ _ C hC hCn U F hU hF hd
  exact ⟨fun z hz => (HP.hasDerivAt_int hC hCn hU hF hd hz).differentiableAt.differentiableWithinAt,
    fun z hz r => HP.main hC hCn hU r F hF hd z hz⟩
end PositivityTheory.Rg.Sw.AbsSt
