-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.Closed.approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T17:10:07.239614+00:00
-- url     : https://prove2.me/submissions/ba82092e-0cc5-4941-a939-68475161651b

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
import Theorems.hex_b7.hex_74.Thm_ReciprocityTheory_MultiplicativeHeights_approxBasis_holds
import Theorems.hex_2d.hex_a7.Thm_ReciprocityTheory_MultiplicativeHeights_approxGraph_holds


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
theorem _root_.solution : ApproxStatement := by
  exact ReciprocityTheory.MultiplicativeHeights.approxBasis_holds ReciprocityTheory.MultiplicativeHeights.approxGraph_holds
end ReciprocityTheory.MultiplicativeHeights.Closed
