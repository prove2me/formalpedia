-- Prove2me | solution 1 for Formalism.CountingSumsFrames.Top.useSegRatio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T16:22:16.27318+00:00
-- url     : https://prove2.me/submissions/ca4edaf4-6cbd-4bc8-b6a0-082578c24214

import Definitions.hex_b1.hex_c0.Def_Formalism_PolynomialDimension_MultinomialDepth_SegmentHypOfIntervalHyp
import Definitions.hex_34.hex_2e.Def_Formalism_PolynomialDimension_MultinomialDepth_SegmentTopRoomPublished
import Definitions.hex_89.hex_7b.Def_Formalism_PolynomialDimension_MultinomialDepth_SegmentBoundThreeHolds
import Definitions.hex_2b.hex_96.Def_Formalism_PolynomialDimension_ChangeLatticeGoodRank
import Theorems.hex_87.hex_03.Thm_Formalism_CountingSumsFrames_segment_ratio_usage


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CountingSumsFrames Formalism.CountingSumsFrames.Top
namespace Formalism.CountingSumsFrames.Top
theorem _root_.solution : Formalism.CountingSumsFrames.UseSegRatio := Formalism.CountingSumsFrames.segment_ratio_usage
end Formalism.CountingSumsFrames.Top
