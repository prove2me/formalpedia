-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.etale_complement_continuity_induction_of_localization_and_pair_lemmas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:11:12.248713+00:00
-- url     : https://prove2.me/submissions/650f5616-beb9-4e28-8915-e0e1a48bbc6a

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_9f.hex_48.Def_Development_EtaleCohomology_CohomologicalPurity_OffContStepPf
import Theorems.hex_31.hex_a2.Thm_LateralTheory_CohomologicalPurity_etale_complement_continuity_induction_of_five_lemma_inputs
import Theorems.hex_32.hex_51.Thm_LateralTheory_CohomologicalPurity_pairFiveR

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
theorem _root_.solution (hL : OffContLoc) (hS : PairFiveS) (hG : OffChaseGeo) : OffContStep :=
  etale_complement_continuity_induction_of_five_lemma_inputs hL hS pairFiveR hG
end LateralTheory.CohomologicalPurity
