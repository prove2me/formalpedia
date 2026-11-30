-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.uniform_constant_at_instance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:34:46.44098+00:00
-- url     : https://prove2.me/submissions/c95fd6cb-203c-40b6-8fc2-d954888344ea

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
import Theorems.hex_9d.hex_5e.Thm_Formalism_MainNotions_G_TopChoiceBounds_uniform_constant_of_master

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (D : D7) (L : SizeData₂ D) (X : Inst D L) (hL : CornerGLContinuity.OrbitPositionsAndSizeBounds D) (hx3 : 3 ≤ L.sc.x) :
    ∃ Ce : ℝ, 0 < Ce ∧ ∀ C : ℝ, Ce ≤ C → Formalism.MainNotions.AuxBlock8.adm1 D L X C := by
  have hr : 1 ≤ rG L.sc := by unfold rG; omega
  have hh : 0 ≤ hG L.sc := by
    unfold hG
    have := L.sc.eps_pos
    linarith
  obtain ⟨Ce, h0, h⟩ := uniform_constant_of_master D hL (rG L.sc) (hG L.sc) hr hh
  exact ⟨Ce, h0, fun C hC => h D L X rfl rfl hx3 C hC⟩
end Formalism.MainNotions.G.TopChoiceBounds
