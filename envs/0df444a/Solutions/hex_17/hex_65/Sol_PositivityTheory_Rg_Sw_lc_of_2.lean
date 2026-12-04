-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.lc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:33:42.097158+00:00
-- url     : https://prove2.me/submissions/13d8a862-a337-4f25-b5aa-15cf39e47246

import Definitions.hex_18.hex_db.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_LcOfCore
import Definitions.hex_18.hex_48.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_CoreTop
import Definitions.hex_39.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_LcOf
import Theorems.hex_f6.hex_b3.Thm_PositivityTheory_Rg_Sw_LC_coreLC_of
import Theorems.hex_b4.hex_2a.Thm_PositivityTheory_Rg_Sw_LC_lc_of_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw
namespace PositivityTheory.Rg.Sw
theorem _root_.solution (h : FFT) : LC := LC.lc_of_core (LC.coreLC_of h)
end PositivityTheory.Rg.Sw
