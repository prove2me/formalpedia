-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.LeafTailRep0_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:59:32.130323+00:00
-- url     : https://prove2.me/submissions/21566624-2da1-44d5-8336-d5025c6bcaa8

import Definitions.hex_bb.hex_62.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailRepPf
import Definitions.hex_db.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailRep0OfVec
import Theorems.hex_27.hex_07.Thm_LateralTheory_CohomologicalPurity_Thom_LeafTailRep0_of_vec
import Theorems.hex_a5.hex_cb.Thm_LateralTheory_CohomologicalPurity_Thom_LeafRepVec_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
namespace LateralTheory.CohomologicalPurity.Thom
theorem _root_.solution (hP : LeafRepPt) : LeafTailRep0 := LeafTailRep0_of_vec (LeafRepVec_of hP)
end LateralTheory.CohomologicalPurity.Thom
