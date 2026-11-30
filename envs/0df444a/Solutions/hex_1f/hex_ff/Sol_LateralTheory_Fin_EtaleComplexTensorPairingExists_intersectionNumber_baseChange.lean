-- Prove2me | solution 1 for LateralTheory.Fin.EtaleComplexTensorPairingExists.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:09:47.088182+00:00
-- url     : https://prove2.me/submissions/779de1a4-ebd1-4d1b-9274-f98c2566ed19

import Definitions.hex_44.hex_bf.Def_Development_EtaleCohomology_TateTwists_EtaleSheafTensorComplexExists
import Definitions.hex_c0.hex_d0.Def_Development_EtaleCohomology_TateTwists_EtaleTensorComplexExistsOfSheafTensorComplex
import Definitions.hex_fb.hex_b4.Def_Development_EtaleCohomology_TateTwists_EtaleTensorProductSheafExistsOfComponents
import Theorems.hex_18.hex_25.Thm_LateralTheory_Fin_EtaleComplexTensorPairingExists_etale_tensor_product_exists_of_components

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleComplexTensorPairingExists
namespace LateralTheory.Fin.EtaleComplexTensorPairingExists
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleComplexTensorPairingExists := etale_tensor_product_exists_of_components
end LateralTheory.Fin.EtaleComplexTensorPairingExists
