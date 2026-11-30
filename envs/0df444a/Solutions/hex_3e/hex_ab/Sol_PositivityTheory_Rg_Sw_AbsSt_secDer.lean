-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.secDer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:19:19.774422+00:00
-- url     : https://prove2.me/submissions/e6b59fe3-e0e5-4819-80e7-3ad368c72835

import Definitions.hex_83.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecDerT
import Definitions.hex_b2.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecDerN
import Definitions.hex_96.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecDerM
import Definitions.hex_f5.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_CycSecM
import Definitions.hex_1c.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecDerFin
import Theorems.hex_f7.hex_73.Thm_PositivityTheory_Rg_Sw_AbsSt_mDer
import Theorems.hex_13.hex_0e.Thm_PositivityTheory_Rg_Sw_AbsSt_nDer
import Theorems.hex_f5.hex_b8.Thm_PositivityTheory_Rg_Sw_AbsSt_secDer_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution : SecDer := secDer_of nDer mDer
end PositivityTheory.Rg.Sw.AbsSt
