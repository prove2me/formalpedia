-- Prove2me | solution 1 for Formalism.CountingSumsFrames.Top.lemmaS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T16:23:06.992244+00:00
-- url     : https://prove2.me/submissions/0c7dc85a-4a2e-4694-9cde-1005e2236913

import Definitions.hex_c4.hex_14.Def_Formalism_PolynomialDimension_MultinomialDepth_LemmaS
import Definitions.hex_59.hex_b1.Def_Formalism_PolynomialDimension_MultinomialDepth_HarmonicLevelCountRec
import Definitions.hex_7e.hex_22.Def_Formalism_PolynomialDimension_MultinomialDepth_BinomialSeriesBound
import Definitions.hex_b4.hex_f6.Def_Formalism_PolynomialDimension_MultinomialDepth_WeylDimPosOfAntitone
import Definitions.hex_75.hex_6e.Def_Formalism_PolynomialDimension_MultinomialDepth_HockeyStickIdentity
import Definitions.hex_9a.hex_82.Def_Formalism_PolynomialDimension_DigitClassCount
import Theorems.hex_7e.hex_c4.Thm_Formalism_CountingSumsFrames_wach_cohomology_top_S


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
theorem _root_.solution : Formalism.CountingSumsFrames.LemmaS := Formalism.CountingSumsFrames.wach_cohomology_top_S
end Formalism.CountingSumsFrames.Top
