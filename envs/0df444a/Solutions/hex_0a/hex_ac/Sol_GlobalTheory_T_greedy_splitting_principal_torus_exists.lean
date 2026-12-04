-- Prove2me | solution 1 for GlobalTheory.T.greedy_splitting_principal_torus_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:33:25.089998+00:00
-- url     : https://prove2.me/submissions/22632d9e-5976-4dd7-a822-a663f2f98453

import Mathlib
import Definitions.hex_2f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_GreedySplittingPrincipalTorusExists
import Definitions.hex_d5.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitSt
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_03.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_GreedySplittingPrincipalTorusExistsStatement
import Theorems.hex_3b.hex_94.Thm_GlobalTheory_greedy_splitting_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G.I2
namespace _root_.GlobalTheory.T
theorem _root_.solution : SplitStatement := by
  first | exact @GlobalTheory.greedy_splitting_exists | exact GlobalTheory.greedy_splitting_exists | (intros; apply GlobalTheory.greedy_splitting_exists <;> assumption)
end _root_.GlobalTheory.T
