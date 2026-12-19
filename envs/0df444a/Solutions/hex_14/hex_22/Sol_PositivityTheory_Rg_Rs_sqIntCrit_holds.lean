-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.sqIntCrit_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:53:12.271119+00:00
-- url     : https://prove2.me/submissions/043e99c9-b4c1-4760-bb4e-951dbf6373ad

import Definitions.hex_d6.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_SqIntCritOfFinTr
import Definitions.hex_cf.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_DiagonalInfinityValues_InfGLValDiag
import Definitions.hex_f6.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_SqIntCritHolds
import Theorems.hex_26.hex_a1.Thm_PositivityTheory_Rg_Rs_finTr_holds
import Theorems.hex_bf.hex_24.Thm_PositivityTheory_Rg_Rs_sqIntCrit_of_finTr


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
theorem _root_.solution : SqIntCrit := sqIntCrit_of_finTr finTr_holds
end PositivityTheory.Rg.Rs
