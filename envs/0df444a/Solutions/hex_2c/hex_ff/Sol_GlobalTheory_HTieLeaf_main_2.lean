-- Prove2me | solution 2 for GlobalTheory.HTieLeaf.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:16:39.61549+00:00
-- url     : https://prove2.me/submissions/bbcd502c-014f-43a4-a741-a44af59077f0

import Mathlib
import Definitions.hex_a6.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGHTie
import Definitions.hex_f6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HtDelta
import Definitions.hex_b5.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHeightBasePairEqModuleProductStatement
import Definitions.hex_de.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProductModulesTypeUniformisersEqPowerStatement
import Definitions.hex_0c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DifferentLocalIdentityFamiliesLemmaH
import Theorems.hex_44.hex_12.Thm_Formalism_L2_SG_NGHTie_hTie_of
import Theorems.hex_54.hex_11.Thm_GlobalTheory_DiffModProd_htDelta
import Theorems.hex_74.hex_3f.Thm_GlobalTheory_T_local_height_base_pair_eq_module_product
import Theorems.hex_87.hex_6a.Thm_GlobalTheory_T_product_modules_type_uniformisers_eq_power


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HTieLeaf
namespace GlobalTheory.HTieLeaf
theorem _root_.solution : Formalism.L2.SG.FamDefs.HTie :=
  Formalism.L2.SG.NGHTie.hTie_of GlobalTheory.T.local_height_base_pair_eq_module_product GlobalTheory.DiffModProd.htDelta GlobalTheory.T.product_modules_type_uniformisers_eq_power
end GlobalTheory.HTieLeaf
