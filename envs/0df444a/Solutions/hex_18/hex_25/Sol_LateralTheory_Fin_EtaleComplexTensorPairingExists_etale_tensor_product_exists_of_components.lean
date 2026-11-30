-- Prove2me | solution 1 for LateralTheory.Fin.EtaleComplexTensorPairingExists.etale_tensor_product_exists_of_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:05:18.039334+00:00
-- url     : https://prove2.me/submissions/b9e51107-ee42-4335-bdd9-bf18a5274d3c

import Definitions.hex_44.hex_bf.Def_Development_EtaleCohomology_TateTwists_EtaleSheafTensorComplexExists
import Definitions.hex_c0.hex_d0.Def_Development_EtaleCohomology_TateTwists_EtaleTensorComplexExistsOfSheafTensorComplex
import Definitions.hex_fb.hex_b4.Def_Development_EtaleCohomology_TateTwists_EtaleTensorProductSheafExistsOfComponents
import Theorems.hex_4e.hex_de.Thm_LateralTheory_Fin_EtaleComplexTensorPairingExists_etale_tensor_product_sheaf_exists_of_components
import Theorems.hex_f6.hex_0c.Thm_LateralTheory_EtaleFoundations_etale_tensor_complex_exists_of_sheaf_tensor_complex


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
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleComplexTensorPairingExists := by
  apply LateralTheory.EtaleFoundations.etale_tensor_complex_exists_of_sheaf_tensor_complex <;> first | exact etale_tensor_product_sheaf_exists_of_components
end LateralTheory.Fin.EtaleComplexTensorPairingExists
