-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.orbit_positions_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:00:31.798951+00:00
-- url     : https://prove2.me/submissions/783c4d0b-3815-46a9-9140-aace3d4717d0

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
import Theorems.hex_74.hex_b2.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_count
import Theorems.hex_a9.hex_63.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_next
import Theorems.hex_03.hex_dd.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_old
import Theorems.hex_b1.hex_06.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_tile
import Theorems.hex_cb.hex_34.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_seg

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
theorem _root_.solution (D : D7) (hR : RestFrames D) : OrbitPositions D := by
  intro n' _ TT r L₁ L₂ u M₀ G' N₁ hr h
  exact ⟨bc_tile h, bc_seg hr h, bc_old hr h, bc_next hr h, bc_count hr h,
    fun hn h2 => hR n' TT r L₁ L₂ u M₀ G' N₁ h hn h2⟩
end Formalism.MainNotions.G.TopChoiceBounds
