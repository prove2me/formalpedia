-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.Closed.balancedSchwarz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T05:31:10.96143+00:00
-- url     : https://prove2.me/submissions/40dd0bd2-d713-4d09-81cd-24a778c65a45

import Definitions.hex_72.hex_65.Def_ReciprocityTheory_SemistableReduction_LemmaH
import Definitions.hex_eb.hex_ab.Def_ReciprocityTheory_SemistableReduction_BalancedSchwarz
import Definitions.hex_14.hex_35.Def_ReciprocityTheory_SemistableReduction_TorsionNonvanish
import Definitions.hex_7e.hex_48.Def_ReciprocityTheory_SemistableReduction_ApproxGraph
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_SemistableReduction_ApproxBasis
import Definitions.hex_49.hex_64.Def_ReciprocityTheory_SemistableReduction_Unipotent
import Definitions.hex_d9.hex_3c.Def_ReciprocityTheory_SemistableReduction_DegAddHolds
import Definitions.hex_01.hex_21.Def_ReciprocityTheory_SemistableReduction_OnePolyGrowth
import Definitions.hex_12.hex_63.Def_ReciprocityTheory_SemistableReduction_BWPoly
import Definitions.hex_1b.hex_c1.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_MvBlowup
import Definitions.hex_e8.hex_76.Def_ReciprocityTheory_SemistableReduction_LatAll
import Theorems.hex_60.hex_73.Thm_ReciprocityTheory_MultiplicativeHeights_balancedSchwarz_holds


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
theorem _root_.solution : BalancedSchwarzStatement := by
  exact ReciprocityTheory.MultiplicativeHeights.balancedSchwarz_holds
end ReciprocityTheory.MultiplicativeHeights.Closed
