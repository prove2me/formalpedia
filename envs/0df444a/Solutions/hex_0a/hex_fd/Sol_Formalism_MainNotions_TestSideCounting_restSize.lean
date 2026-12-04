-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.restSize
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:17:13.085526+00:00
-- url     : https://prove2.me/submissions/3e6fc9fc-a1ad-4de2-b51a-97c170c07f62

import Definitions.hex_30.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfTwo
import Definitions.hex_97.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_LogSizeBoundLe
import Theorems.hex_b3.hex_7f.Thm_Formalism_MainNotions_TestSideCounting_sizeStep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution : RestSize := ⟨4, 2, by norm_num, by norm_num, fun C hC => sizeStep C hC⟩
end Formalism.MainNotions.TestSideCounting
