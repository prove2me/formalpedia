-- Prove2me | solution 1 for GlobalTheory.greedy_splitting_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:00:37.926149+00:00
-- url     : https://prove2.me/submissions/12848067-ee87-4ffa-b7d4-66196bcac7ed

import Mathlib
import Definitions.hex_d5.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitSt
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_93.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsBasisSpanEqOfDiscrete
import Definitions.hex_8f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_PrincipalTorusEqZeroOfImLattice
import Definitions.hex_0a.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsShortIndependentIsU
import Definitions.hex_e2.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsShortIntegersSpan
import Definitions.hex_9f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ThickSplitRealSpanBot
import Definitions.hex_23.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_DivSqLeOfForallDivAddSqLe
import Definitions.hex_2f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_GreedySplittingPrincipalTorusExists
import Theorems.hex_e7.hex_29.Thm_GlobalTheory_exists_short_independent_isU
import Theorems.hex_1e.hex_67.Thm_GlobalTheory_exists_short_integers_span
import Theorems.hex_a7.hex_3c.Thm_GlobalTheory_greedy_splitting_thin
import Theorems.hex_87.hex_62.Thm_GlobalTheory_principalTorus_im_perfect
import Theorems.hex_ae.hex_17.Thm_GlobalTheory_thickSplit_bot
import Theorems.hex_88.hex_72.Thm_GlobalTheory_transference_discrete_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G.I2
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : SplitStatement := by
  intro E _ _ _ X DF P
  by_cases h : X.la1 < P.th
  · exact greedy_splitting_thin exists_short_integers_span
      (exists_short_independent_isU transference_discrete_lattice principalTorus_im_perfect)
      E X DF P h
  · exact ⟨⊥, thickSplit_bot E X DF P h⟩
end GlobalTheory
