-- Prove2me | solution 1 for LateralTheory.Fin.EtaleTensorPairQuasiIsoOfFlatQuasiIso.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:17:39.851369+00:00
-- url     : https://prove2.me/submissions/f76b95eb-cd14-4de7-ab74-46bafba9e91a

import Definitions.hex_34.hex_c7.Def_Development_EtaleCohomology_TateTwists_acycIffPf
import Definitions.hex_1d.hex_6f.Def_Development_EtaleCohomology_TateTwists_ColumnOf
import Definitions.hex_7d.hex_65.Def_Development_EtaleCohomology_TateTwists_StepPf
import Definitions.hex_3a.hex_a4.Def_Development_EtaleCohomology_TateTwists_TensorVanishing
import Definitions.hex_20.hex_55.Def_Development_EtaleCohomology_TateTwists_acycPf
import Definitions.hex_95.hex_1a.Def_Development_EtaleCohomology_TateTwists_conePf
import Definitions.hex_20.hex_e3.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPreservesQuasiIsoOfAcyclicAndCone
import Definitions.hex_78.hex_e9.Def_Development_EtaleCohomology_TateTwists_EtaleComplexAcyclicIffLocalExactness
import Theorems.hex_93.hex_db.Thm_LateralTheory_Fin_EtaleTensorPairQuasiIsoOfFlatQuasiIso_etale_tensor_quasiIso_of_acyclic_cone

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleTensorPairQuasiIsoOfFlatQuasiIso
namespace LateralTheory.Fin.EtaleTensorPairQuasiIsoOfFlatQuasiIso
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleTensorPairQuasiIsoOfFlatQuasiIso := etale_tensor_quasiIso_of_acyclic_cone
end LateralTheory.Fin.EtaleTensorPairQuasiIsoOfFlatQuasiIso
