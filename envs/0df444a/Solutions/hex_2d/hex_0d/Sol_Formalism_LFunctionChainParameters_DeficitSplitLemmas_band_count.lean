-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.DeficitSplitLemmas.band_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T10:27:20.20288+00:00
-- url     : https://prove2.me/submissions/9eee4117-3112-48eb-9415-e657083cc101

import Definitions.hex_92.hex_83.Def_Formalism_SizeWindowBrackets_SecondKindBucket
import Definitions.hex_13.hex_c6.Def_Formalism_LogFactorialBounds_LogFactorialProofs_PrimeSum
import Definitions.hex_3e.hex_e8.Def_Formalism_RankGapBounds_RankGapProofs_RankGapDecayHypothesis
import Definitions.hex_76.hex_a8.Def_Formalism_RankGapBounds_RankGapProofs_PmModulusFacts
import Definitions.hex_bb.hex_22.Def_Formalism_RankGapBounds_RankGapProofs_FourNotDvdOddSqAddOne
import Definitions.hex_74.hex_45.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AdmissibleSchurLemma
import Theorems.hex_6e.hex_ad.Thm_Formalism_LFunctionChainParameters_DeficitSplitLemmas_interval_count

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.DeficitSplitLemmas
open Finset Classical
noncomputable section
namespace Formalism.LFunctionChainParameters.DeficitSplitLemmas
theorem _root_.solution : BandCount := by
  intro P c s hP hc hs
  have h := interval_count (P * (1 - c)) (P * (1 + c)) s (by nlinarith) hs
  linarith
end Formalism.LFunctionChainParameters.DeficitSplitLemmas
