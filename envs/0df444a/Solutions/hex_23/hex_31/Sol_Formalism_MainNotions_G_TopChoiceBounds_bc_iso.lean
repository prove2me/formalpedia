-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bc_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:35:14.768103+00:00
-- url     : https://prove2.me/submissions/9ca44de0-2ab2-4a27-b286-c276c2d2e59c

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_8c.hex_25.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_fwd_le
import Theorems.hex_b9.hex_6a.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_fwd_gt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions.CornerGLContinuity
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {n u y a : ℕ} (hy : y < n) (hua : u ≤ a) (han : a + u < n) (h : y + u < a ∨ a + u < y) :
    u < fwd n y a ∧ u < fwd n a y := by
  rcases h with h | h
  · rw [bc_fwd_le (by omega) (by omega), bc_fwd_gt (by omega) (by omega)]
    omega
  · rw [bc_fwd_gt hy (by omega), bc_fwd_le hy (by omega)]
    omega
end Formalism.MainNotions.G.TopChoiceBounds
