-- Prove2me | solution 1 for GroundTheory.BlockD.ThmBHecke.finPart_mul_incA_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:38:36.223404+00:00
-- url     : https://prove2.me/submissions/dfcf4b4e-1ec0-4cee-a529-f73a71330070

import Mathlib
import Definitions.hex_ab.hex_79.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeTensor
import Definitions.hex_42.hex_0b.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeIdem
import Theorems.hex_7e.hex_11.Thm_GroundTheory_BlockD_ThmBHecke_finPart_mem_intAE_iff
import Theorems.hex_00.hex_18.Thm_GroundTheory_BlockD_ThmBHecke_adeleEquiv_incA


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
  GroundTheory.Global.SemiLocal
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.ThmBHecke
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GroundTheory.BlockD.ThmBHecke
theorem _root_.solution (e : AE F E) (x : E) :
    finPart F E (e * incA F E x) ∈ intAE F E ↔
      ∀ w, (adeleEquiv F E e).2 w * algebraMap E (w.adicCompletion E) x ∈ w.adicCompletionIntegers E := by
  rw [finPart_mem_intAE_iff, map_mul, adeleEquiv_incA]
  rfl
end GroundTheory.BlockD.ThmBHecke
