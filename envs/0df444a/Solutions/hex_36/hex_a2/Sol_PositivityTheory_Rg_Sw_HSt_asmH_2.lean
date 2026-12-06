-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.HSt.asmH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:37:15.552096+00:00
-- url     : https://prove2.me/submissions/1b4647c0-4bf8-4852-9540-2fe62abcf45f

import Definitions.hex_9d.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_AsmCore
import Definitions.hex_5c.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_TopHolPf
import Definitions.hex_4f.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_FarId
import Definitions.hex_b0.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_SmoothTop
import Definitions.hex_f9.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_AsmH
import Theorems.hex_7e.hex_28.Thm_PositivityTheory_Rg_Sw_HSt_Conv_smoothX
import Theorems.hex_04.hex_2b.Thm_PositivityTheory_Rg_Sw_HSt_asmH_of
import Theorems.hex_5b.hex_37.Thm_PositivityTheory_Rg_Sw_HSt_expLie
import Theorems.hex_dc.hex_c2.Thm_PositivityTheory_Rg_Sw_HSt_farId
import Theorems.hex_76.hex_7d.Thm_PositivityTheory_Rg_Sw_HSt_rcCongr
import Theorems.hex_5a.hex_02.Thm_PositivityTheory_Rg_Sw_HSt_topHol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
namespace PositivityTheory.Rg.Sw.HSt
theorem _root_.solution : AsmH :=
  asmH_of farId Conv.smoothX topHol rcCongr (fun _ x Z t hx => expLie x Z t hx)
end PositivityTheory.Rg.Sw.HSt
