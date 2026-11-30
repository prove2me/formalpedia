-- Prove2me | solution 1 for GroundTheory.BlockD.ThmBHecke.adeleEquiv_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:42:44.581336+00:00
-- url     : https://prove2.me/submissions/73540e58-6fa7-4d66-a299-53453fc445c9

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_bb.hex_41.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteTensor
import Definitions.hex_ab.hex_79.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeTensor
import Theorems.hex_80.hex_d9.Thm_GroundTheory_BlockD_ThmBHecke_adeleEquiv_tmul
import Theorems.hex_f8.hex_90.Thm_GroundTheory_BlockD_ThmBHecke_finEquiv_tmul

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
theorem _root_.solution (z : AE F E) : (adeleEquiv F E z).2 = finEquiv F E (finPart F E z) := by
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    rfl
  | tmul a x =>
    rw [adeleEquiv_tmul]
    change (algebraMap E 𝔸[E] x).2 * (adeleMap F E a).2 = finEquiv F E (sndA F a ⊗ₜ x)
    rw [finEquiv_tmul]
    rfl
  | add y z hy hz =>
    rw [map_add, map_add, map_add, ← hy, ← hz]
    rfl
end GroundTheory.BlockD.ThmBHecke
