-- Prove2me | solution 1 for LateralTheory.Fin.EtaleTensorPairUniversalProperty.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:13:58.839946+00:00
-- url     : https://prove2.me/submissions/5bc4846f-afdf-4bf2-9b6a-e50ab92929ed

import Definitions.hex_4a.hex_fd.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairingDegreewiseUniversalOfSheafific
import Definitions.hex_17.hex_a9.Def_Development_EtaleCohomology_TateTwists_EtaleTensorUniversalPropertyOfDegreewise
import Definitions.hex_c2.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleTensorComplexUniversalOfDegreewise
import Theorems.hex_f9.hex_b4.Thm_LateralTheory_Fin_EtaleTensorPairUniversalProperty_etale_tensor_complex_universal_of_degreewise

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleTensorPairUniversalProperty
namespace LateralTheory.Fin.EtaleTensorPairUniversalProperty
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleTensorPairUniversalProperty := etale_tensor_complex_universal_of_degreewise
end LateralTheory.Fin.EtaleTensorPairUniversalProperty
