-- Prove2me | solution 1 for LateralTheory.Fin.EtaleSheafificationSectionsLocallyFromPresheaf.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:38:21.700134+00:00
-- url     : https://prove2.me/submissions/0da1e885-8dd8-48fe-8e4a-5299ae1cb582

import Definitions.hex_e6.hex_e5.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionsEqOfLocallyEq
import Definitions.hex_b9.hex_c7.Def_Development_EtaleCohomology_TateTwists_EtaleSheafLocalizationPropertiesOfComponents
import Theorems.hex_5b.hex_f9.Thm_LateralTheory_Fin_EtaleSheafificationSectionsLocallyFromPresheaf_etale_sheaf_localization_properties_of_components

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleSheafificationSectionsLocallyFromPresheaf
namespace LateralTheory.Fin.EtaleSheafificationSectionsLocallyFromPresheaf
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleSheafificationSectionsLocallyFromPresheaf := etale_sheaf_localization_properties_of_components
end LateralTheory.Fin.EtaleSheafificationSectionsLocallyFromPresheaf
