-- Prove2me | solution 1 for LateralTheory.E.LeafMapFPPf2.morphismDescent_of_isLimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:17:46.130456+00:00
-- url     : https://prove2.me/submissions/67218f03-1742-4403-aadf-ac2182afd2e9

import Definitions.hex_1e.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_LeafMapFPPf
import Definitions.hex_d8.hex_bb.Def_Development_EtaleCohomology_EtaleSheaves_DgMapIsPullback
import Theorems.hex_65.hex_bc.Thm_LateralTheory_E_LeafMapFPPf2_stages
import Theorems.hex_b0.hex_bc.Thm_LateralTheory_E_LeafMapFPPf_morphismDescent_of_isLimit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendChainPf
  LateralTheory.E.LeafDescendFPPf LateralTheory.E.LeafPairFPPf LateralTheory.E.LeafMapFPPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafMapFPPf2
namespace LateralTheory.E.LeafMapFPPf2
theorem _root_.solution (hL : LeafLimFP) : LeafMapFP := LateralTheory.E.LeafMapFPPf.morphismDescent_of_isLimit hL stages
end LateralTheory.E.LeafMapFPPf2
