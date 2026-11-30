-- Prove2me | solution 1 for GlobalTheory.IdxInt.Model.cint_even
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T17:50:19.425584+00:00
-- url     : https://prove2.me/submissions/aeab3da4-6708-42ae-8b2d-229ff8c17369

import Mathlib
import Definitions.hex_c5.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Cint
import Definitions.hex_9e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumRefine
import Definitions.hex_15.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CintTranslate
import Theorems.hex_64.hex_d8.Thm_GlobalTheory_IdxInt_Model_cint_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.IdxInt GlobalTheory.IdxInt.Model
open GlobalTheory.IdxInt
variable {W : Type} [AddCommGroup W]
namespace GlobalTheory.IdxInt.Model
theorem _root_.solution : cint (⊤ : AddSubgroup ℤ) (ind (· ∈ AddSubgroup.zmultiples (2 : ℤ))) = 1 / 2 := by
  have : (AddSubgroup.zmultiples (2 : ℤ)).relIndex ⊤ = 2 := by
    rw [AddSubgroup.relIndex_top_right, Int.index_zmultiples]; rfl
  rw [cint_ind le_top (by rw [this]; norm_num), this]; norm_num
end GlobalTheory.IdxInt.Model
