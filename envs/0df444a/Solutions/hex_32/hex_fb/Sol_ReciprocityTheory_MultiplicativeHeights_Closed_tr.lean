-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.Closed.tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T14:45:07.73491+00:00
-- url     : https://prove2.me/submissions/4fe59a38-14e9-4452-a624-14b5ef00d71c

import Definitions.hex_78.hex_be.Def_ReciprocityTheory_SemistableReduction_FinrankRestrictTotalDegree
import Definitions.hex_7a.hex_8f.Def_ReciprocityTheory_SemistableReduction_RankEqualityHolds
import Definitions.hex_90.hex_7d.Def_ReciprocityTheory_SemistableReduction_CauchyInequalityOnTorus
import Definitions.hex_d1.hex_88.Def_ReciprocityTheory_SemistableReduction_GenericImageFinite
import Definitions.hex_03.hex_bc.Def_ReciprocityTheory_SemistableReduction_IntegralClosureRankAndResidueTrdegLe
import Definitions.hex_7b.hex_44.Def_ReciprocityTheory_SemistableReduction_GaussExtensionAndResidueTrdegEq
import Mathlib
import Definitions.hex_67.hex_c0.Def_ReciprocityTheory_SemistableReduction_DetSubtypeCompAssociatedProd
import Definitions.hex_2e.hex_8a.Def_ReciprocityTheory_SemistableReduction_NormValuationEqFactorization
import Definitions.hex_10.hex_09.Def_ReciprocityTheory_SemistableReduction_AlgAll
import Theorems.hex_ce.hex_96.Thm_ReciprocityTheory_MultiplicativeHeights_residueTrdegLe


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
theorem _root_.solution : TRStatement := residueTrdegLe
end ReciprocityTheory.MultiplicativeHeights.Closed
