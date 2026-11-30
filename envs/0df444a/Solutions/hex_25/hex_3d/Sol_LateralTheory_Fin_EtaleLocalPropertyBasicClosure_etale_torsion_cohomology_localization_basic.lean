-- Prove2me | solution 1 for LateralTheory.Fin.EtaleLocalPropertyBasicClosure.etale_torsion_cohomology_localization_basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:45:44.819655+00:00
-- url     : https://prove2.me/submissions/243a0ade-5317-4bdd-82cd-6339b70f9c3a

import Definitions.hex_17.hex_35.Def_Development_EtaleCohomology_TateTwists_EtaleLocalPropertyBasicClosureProperties
import Definitions.hex_f3.hex_30.Def_Development_EtaleCohomology_TateTwists_EtaleTorsionCohomologyLocalizationBasic
import Theorems.hex_7a.hex_b1.Thm_LateralTheory_EtaleFoundations_etale_local_property_basic_closure_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleLocalPropertyBasicClosure
namespace LateralTheory.Fin.EtaleLocalPropertyBasicClosure
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleLocalPropertyBasicClosure := by
  apply LateralTheory.EtaleFoundations.etale_local_property_basic_closure_properties
end LateralTheory.Fin.EtaleLocalPropertyBasicClosure
