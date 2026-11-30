-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.etale_complement_continuity_induction_of_five_lemma_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:03:40.838733+00:00
-- url     : https://prove2.me/submissions/18878b86-d823-446f-a17f-5c28922d2c7b

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_9f.hex_48.Def_Development_EtaleCohomology_CohomologicalPurity_OffContStepPf
import Theorems.hex_dd.hex_01.Thm_P2M_LateralTheory_CohomologicalPurity_offContStep_of__6f99bdc406b1
import Theorems.hex_b3.hex_2e.Thm_LateralTheory_CohomologicalPurity_offExcMV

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
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution (hL : OffContLoc) (hS : PairFiveS) (hR : PairFiveR) (hG : OffChaseGeo) : OffContStep :=
  offContStep_of' hL offExcMV (hG hS hR)
end LateralTheory.CohomologicalPurity
