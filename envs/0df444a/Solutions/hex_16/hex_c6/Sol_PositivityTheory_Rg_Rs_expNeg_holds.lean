-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.expNeg_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T20:38:19.496861+00:00
-- url     : https://prove2.me/submissions/3af7ce27-8d1c-48b9-8927-b1e47f0a6666

import Definitions.hex_0c.hex_1b.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_SqIntCritOf
import Definitions.hex_9f.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UnipotentVanishing_InfAtUnipInvEqZero
import Definitions.hex_d9.hex_a0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_TopNeg
import Theorems.hex_b9.hex_0b.Thm_PositivityTheory_Rg_Rs_count_holds
import Theorems.hex_4f.hex_6c.Thm_PositivityTheory_Rg_Rs_expNeg_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
namespace PositivityTheory.Rg.Rs
theorem _root_.solution : ExpNeg := expNeg_of count_holds
end PositivityTheory.Rg.Rs
