-- Prove2me | solution 1 for LateralTheory.Fin.EtaleTensorPairUniversalProperty.etale_tensor_complex_degreewise_universal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:08:22.690759+00:00
-- url     : https://prove2.me/submissions/52359751-8dca-4076-842e-5c8548340614

import Definitions.hex_4a.hex_fd.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairingDegreewiseUniversalOfSheafific
import Definitions.hex_17.hex_a9.Def_Development_EtaleCohomology_TateTwists_EtaleTensorUniversalPropertyOfDegreewise
import Definitions.hex_c2.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleTensorComplexUniversalOfDegreewise
import Theorems.hex_4a.hex_40.Thm_LateralTheory_EtaleFoundations_etale_tensor_pairing_degreewise_universal_of_sheafification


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
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleTensorDegreewiseMapExists := by
  apply LateralTheory.EtaleFoundations.etale_tensor_pairing_degreewise_universal_of_sheafification
end LateralTheory.Fin.EtaleTensorPairUniversalProperty
