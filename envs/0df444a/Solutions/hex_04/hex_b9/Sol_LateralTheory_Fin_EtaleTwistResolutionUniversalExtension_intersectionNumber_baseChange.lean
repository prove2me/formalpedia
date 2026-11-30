-- Prove2me | solution 1 for LateralTheory.Fin.EtaleTwistResolutionUniversalExtension.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:13:45.738115+00:00
-- url     : https://prove2.me/submissions/84bce3b2-428d-406d-bd7f-dc18b8a19953

import Definitions.hex_60.hex_3c.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveSheafSectionsInjectiveHolds
import Definitions.hex_c1.hex_5b.Def_Development_EtaleCohomology_TateTwists_ZmodInjectiveModuleFlatHolds
import Definitions.hex_4d.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveExtensionAlongQuasiIsoFromSingle
import Definitions.hex_ca.hex_3c.Def_Development_EtaleCohomology_TateTwists_EtaleTwistedResolutionExistsOfFlatSections
import Theorems.hex_82.hex_46.Thm_LateralTheory_Fin_EtaleTwistResolutionUniversalExtension_etale_twisted_resolution_exists_of_flat_sections

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleTwistResolutionUniversalExtension
namespace LateralTheory.Fin.EtaleTwistResolutionUniversalExtension
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleTwistResolutionUniversalExtension := etale_twisted_resolution_exists_of_flat_sections
end LateralTheory.Fin.EtaleTwistResolutionUniversalExtension
