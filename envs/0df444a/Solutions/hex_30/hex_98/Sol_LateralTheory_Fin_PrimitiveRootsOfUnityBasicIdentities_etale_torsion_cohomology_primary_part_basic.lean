-- Prove2me | solution 1 for LateralTheory.Fin.PrimitiveRootsOfUnityBasicIdentities.etale_torsion_cohomology_primary_part_basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:56:26.353405+00:00
-- url     : https://prove2.me/submissions/ec228ed9-d971-4ba6-8a8a-393134cf6139

import Definitions.hex_e4.hex_5e.Def_Development_EtaleCohomology_TateTwists_CyclotomicPrimitiveRootProductIdentitiesOfAdjoin
import Definitions.hex_81.hex_88.Def_Development_EtaleCohomology_TateTwists_EtaleTorsionCohomologyPrimaryPartBasic
import Theorems.hex_ed.hex_3c.Thm_LateralTheory_EtaleFoundations_PrimPf_cyclotomic_primitive_root_product_identities_of_adjoin_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.PrimitiveRootsOfUnityBasicIdentities
namespace LateralTheory.Fin.PrimitiveRootsOfUnityBasicIdentities
theorem _root_.solution : LateralTheory.EtaleFoundations.PrimitiveRootsOfUnityBasicIdentities := by
  apply LateralTheory.EtaleFoundations.PrimPf.cyclotomic_primitive_root_product_identities_of_adjoin_root
end LateralTheory.Fin.PrimitiveRootsOfUnityBasicIdentities
