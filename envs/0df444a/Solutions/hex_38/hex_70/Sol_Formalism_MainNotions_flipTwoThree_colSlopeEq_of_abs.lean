-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.colSlopeEq_of_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:51:55.89286+00:00
-- url     : https://prove2.me/submissions/fff68187-5c65-43b6-9028-4c2efb6bec9a

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Theorems.hex_1b.hex_d2.Thm_Formalism_MainNotions_flipTwoThree_columnHypotheses
import Theorems.hex_13.hex_60.Thm_Formalism_MainNotions_flipTwoThree_sum_weight_eq_colAbs
import Theorems.hex_75.hex_73.Thm_Formalism_BasicNotions_Ranks_N_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Module NumberField Formalism.BasicNotions IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (h : ColSlopeAbs) (D : D7) : ColSlopeEq D := by
  intro u hu
  obtain ⟨μs, h1, h2⟩ := h _ _ _ _ _ _ _ _ _ _ _ _ (columnHypotheses D u) hu.toG
  refine ⟨μs, h1, ?_⟩
  rw [h2]
  congr 2
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [sum_weight_eq_colAbs, Ranks.N_zero]
end Formalism.MainNotions.flipTwoThree
