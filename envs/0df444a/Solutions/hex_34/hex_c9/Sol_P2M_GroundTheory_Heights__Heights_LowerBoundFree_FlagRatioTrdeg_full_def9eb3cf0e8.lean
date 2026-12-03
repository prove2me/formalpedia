-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_full_def9eb3cf0e8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:21:44.790149+00:00
-- url     : https://prove2.me/submissions/cbefab71-3a47-4ed3-bd74-2452062657fc

import Mathlib
import Definitions.hex_ad.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagRatioTrdeg
import Definitions.hex_62.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotAlgIndep
import Definitions.hex_ca.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotIdentity
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Theorems.hex_d3.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_proof_5bb56f385632
import Theorems.hex_b0.hex_65.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_FlagPivotAlgIndep_proof_44ea948c3225
import Theorems.hex_78.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_FlagPivotIdentity_proof_2cf7cdf673c3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace FlagRatioTrdeg
theorem _root_.solution : FlagRatioTrdeg.Statement := FlagRatioTrdeg.proof
end FlagRatioTrdeg
end GroundTheory.Heights₂.Heights.LowerBoundFree
