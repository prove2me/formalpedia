-- Prove2me | solution 1 for GroundTheory.BlockD.ThmBHecke.continuous_ideleEquiv_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:22:24.299998+00:00
-- url     : https://prove2.me/submissions/12941173-d85a-4eac-9740-e3b425596efc

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_bb.hex_41.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteTensor
import Definitions.hex_ab.hex_79.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeTensor
import Theorems.hex_aa.hex_e3.Thm_GroundTheory_BlockD_ThmBHecke_continuous_adeleEquiv_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped TensorProduct NumberField.AdeleRing
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GroundTheory.Global GroundTheory.Global.AdeleBaseChange
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.ThmBHecke
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GroundTheory.BlockD.ThmBHecke
theorem _root_.solution : Continuous (ideleEquiv F E).symm :=
  Units.continuous_iff.2 ⟨continuous_adeleEquiv_symm.comp Units.continuous_val,
    continuous_adeleEquiv_symm.comp Units.continuous_coe_inv⟩
end GroundTheory.BlockD.ThmBHecke
