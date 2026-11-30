-- Prove2me | solution 1 for GlobalTheory.T.tube_chain_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T04:33:54.418708+00:00
-- url     : https://prove2.me/submissions/84a6cbdc-9c52-4f68-9ac1-daa1c63c3476

import Mathlib
import Definitions.hex_cf.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TubeChainHolds
import Definitions.hex_89.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_StripEntire
import Definitions.hex_16.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TubeChainHoldsStatement
import Theorems.hex_35.hex_90.Thm_GlobalTheory_CompanionTheory_TubeFourier_tubeChain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.RgEis.TubeChain := by
  first | exact @GlobalTheory.CompanionTheory.TubeFourier.tubeChain | exact GlobalTheory.CompanionTheory.TubeFourier.tubeChain | (intros; apply GlobalTheory.CompanionTheory.TubeFourier.tubeChain <;> assumption)
end _root_.GlobalTheory.T
