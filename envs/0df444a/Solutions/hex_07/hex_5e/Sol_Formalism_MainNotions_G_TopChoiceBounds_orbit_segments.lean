-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.orbit_segments
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:02:00.646601+00:00
-- url     : https://prove2.me/submissions/ca7d82f5-9f5b-4e9d-aace-cfcb78634e36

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
import Theorems.hex_9e.hex_ea.Thm_Formalism_MainNotions_G_TopChoiceBounds_bs_segs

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
theorem _root_.solution (D : D7) (L : SizeData₂ D) : ∀ (n' : ℕ) (TT : Finset (Fin n')),
    IsGoodOrbit n' TT (L2 D L.sc) (KG L.sc) (rG L.sc) L.sc.delta1 (hG L.sc) L.sc.x →
    L2 D L.sc < goodU L.sc.delta1 → 3 * Gp L.sc ≤ n' →
    (∃ x ∈ TT, IsTypeV x) ∧ 2 ≤ numSeg TT ∧ Formalism.MainNotions.flipOneThree.EvenGapHyp TT (Gp L.sc) (N1 L.sc) := by
  intro n' TT hg hu h3
  exact bs_segs TT (rG L.sc) 0 (L2 D L.sc) (goodU L.sc.delta1) (orbitSmallMultiplicity (rG L.sc) (hG L.sc) L.sc.x) (Gp L.sc) (N1 L.sc)
    (by unfold rG; omega) ⟨Nat.zero_le _, hu, rfl, h3, hg⟩
end Formalism.MainNotions.G.TopChoiceBounds
