-- Prove2me | solution 1 for LateralTheory.Fin.EtaleCochainSemilinearMapOnClasses.etale_evaluation_map_basic_of_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T16:49:36.298156+00:00
-- url     : https://prove2.me/submissions/d277c80a-3be3-471c-85e5-36e3727c0e11

import Definitions.hex_ba.hex_51.Def_Development_EtaleCohomology_TateTwists_PpEvBasicPf
import Definitions.hex_51.hex_a1.Def_Development_EtaleCohomology_TateTwists_PpEvMkPf
import Definitions.hex_a9.hex_59.Def_Development_EtaleCohomology_TateTwists_PpEvDeltaPf
import Definitions.hex_84.hex_95.Def_Development_EtaleCohomology_TateTwists_EtaleSemilinearCohomologyOperationExistsOfEvalua
import Definitions.hex_93.hex_89.Def_Development_EtaleCohomology_TateTwists_EtaleCohomologyEvaluationConnectingHom
import Theorems.hex_77.hex_7e.Thm_LateralTheory_EtaleFoundations_pp_ev_basic_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleCochainSemilinearMapOnClasses
namespace LateralTheory.Fin.EtaleCochainSemilinearMapOnClasses
theorem _root_.solution : LateralTheory.EtaleFoundations.pp_ev_basic := by
  apply LateralTheory.EtaleFoundations.pp_ev_basic_of
end LateralTheory.Fin.EtaleCochainSemilinearMapOnClasses
