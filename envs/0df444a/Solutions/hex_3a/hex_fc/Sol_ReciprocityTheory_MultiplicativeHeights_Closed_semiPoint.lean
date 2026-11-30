-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.Closed.semiPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:00:13.708663+00:00
-- url     : https://prove2.me/submissions/4fabae64-567d-48ba-af66-4f9d898d00f0

import Definitions.hex_5c.hex_f8.Def_ReciprocityTheory_SemistableReduction_SemiDeg
import Definitions.hex_c9.hex_d3.Def_ReciprocityTheory_SemistableReduction_SemiContract
import Definitions.hex_e8.hex_76.Def_ReciprocityTheory_SemistableReduction_LatAll
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Theorems.hex_b6.hex_5c.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_degAdd
import Theorems.hex_f6.hex_83.Thm_ReciprocityTheory_MultiplicativeHeights_semiDeg_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.Closed
open ReciprocityTheory.MultiplicativeHeights
namespace ReciprocityTheory.MultiplicativeHeights.Closed
theorem _root_.solution : SemiPointStatement := semiDeg_holds degAdd
end ReciprocityTheory.MultiplicativeHeights.Closed
