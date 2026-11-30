-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.stmtFTauSz_of_rest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:03:15.844046+00:00
-- url     : https://prove2.me/submissions/8cdf248a-93a0-49f7-94c0-c70a9eb721c4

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
import Theorems.hex_5d.hex_8b.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_at
import Theorems.hex_11.hex_a6.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_rG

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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hR : RestTauSz Fm) : CornerGLContinuity.FamilyCutSizesOfRamificationSandwich Fm := by
  rintro ⟨Ce9, h90, x9, h9⟩
  obtain ⟨Ce, x0, hH⟩ := hR
  refine ⟨bt_C Fm.GK ((⌈8 * ((2 + 8 * eps) + 2) / eps⌉₊ + 1 : ℕ) : ℝ) (Ce9 + 1), max x0 x9, fun x hx i => ?_⟩
  obtain ⟨S, H⟩ := hH x (le_trans (le_max_left _ _) hx) i
  have := bt_at (Fm.Gx x i) Fm.GK Fm.GK_nonneg Ce S (Ce9 + 1) H (by linarith only [h90])
    (h9 x (le_trans (le_max_right _ _) hx) i).1
  rwa [bt_rG] at this
end Formalism.MainNotions.G.TopChoiceBounds
