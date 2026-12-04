-- Prove2me | solution 1 for UpperTheory.T3.smallOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:39:53.330477+00:00
-- url     : https://prove2.me/submissions/bba6dd8f-50d3-423b-9d9f-57d4de4bf7e1

import Definitions.hex_48.hex_ad.Def_Development_AutomorphicArithmetic_ShortNorms_SmallOneOf
import Definitions.hex_e6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormPrimesImagQuadShortIntervalLowerBoundStatement
import Definitions.hex_f2.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PrimesInProgressionsRelativeErrorStatement
import Definitions.hex_25.hex_54.Def_Development_AutomorphicArithmetic_ShortNorms_Primes
import Theorems.hex_df.hex_7d.Thm_GlobalTheory_T_primesInProgressions_relativeError
import Theorems.hex_5b.hex_89.Thm_UpperTheory_T3_smallOne_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.T3
theorem _root_.solution : UpperTheory.T3.SmallOne := UpperTheory.T3.smallOne_of GlobalTheory.T.primesInProgressions_relativeError
end UpperTheory.T3
