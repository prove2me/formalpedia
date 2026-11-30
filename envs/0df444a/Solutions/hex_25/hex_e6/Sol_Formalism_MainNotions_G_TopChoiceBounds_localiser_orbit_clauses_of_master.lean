-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.localiser_orbit_clauses_of_master
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:35:14.726153+00:00
-- url     : https://prove2.me/submissions/851dd27f-ed7b-4566-9c92-d8946787414e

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
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
open Formalism.BasicNotions Formalism.MainNotions.G
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (D : D7) (h : Formalism.MainNotions.CornerGLContinuity.OrbitPositionsAndSizeBounds D) : Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_RestOrbit D := by
  intro r hh hr _ n' _ TT L₁ L₂ de x hn _ hL12 _ _ _ hLu h3 hg u G' N₁ T ell
  obtain ⟨_, _, _, _, _, hF⟩ := h.1 n' TT r L₁ L₂ (goodU de) (orbitSmallMultiplicity r hh x) (goodG' r de hh x) (orbitWindowCount r de hh x)
    (by omega) ⟨by omega, hLu, rfl, h3, hg⟩
  obtain ⟨F, hTT, hV, c1, c2, c3, c4, c5⟩ := hF hn hr
  refine ⟨F, hTT, hV, ?_, c2, fun j => ⟨(c3 j).1.le, (c3 j).2⟩, c4, c5⟩
  intro j i hi
  obtain ⟨s, hs, hm, hc⟩ := c1 j
  exact ⟨s, hs, hm, hc i hi⟩
end Formalism.MainNotions.G.TopChoiceBounds
