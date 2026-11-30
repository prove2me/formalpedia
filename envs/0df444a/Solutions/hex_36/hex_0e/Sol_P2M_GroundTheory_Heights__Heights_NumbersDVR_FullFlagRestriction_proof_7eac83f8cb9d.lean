-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_FullFlagRestriction_proof_7eac83f8cb9d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:06:52.676757+00:00
-- url     : https://prove2.me/submissions/cbed7bc3-a1dc-4c18-a699-ae17e9af681b

import Mathlib
import Definitions.hex_b8.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictBundle
import Definitions.hex_9b.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrict
import Theorems.hex_89.hex_99.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_exists_resFlag_821b6f9e8dcd
import Theorems.hex_1b.hex_30.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_mcIdeal_genPt_fbc647e558d5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace FullFlagRestriction
theorem _root_.solution : FullFlagRestriction.Statement := by
  intro O _ _ _ Ω _ _ K _ ι _ x d N V _ _ B _ Q _ hQ hPQ
  obtain ⟨_, hQh, hQr⟩ := hQ
  refine ⟨mcIdeal_genPt Q hQh, resBundle B hPQ, rfl, fun fl => ?_⟩
  obtain ⟨fl', h1, h2⟩ := exists_resFlag hPQ hQr fl
  exact ⟨fl', h1, h2⟩
end FullFlagRestriction
end GroundTheory.Heights₂.Heights.NumbersDVR
