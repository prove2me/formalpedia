-- Prove2me | solution 1 for GlobalTheory.T.holAtlas_isForm_del
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T20:44:10.371452+00:00
-- url     : https://prove2.me/submissions/b8ede12b-4ad9-41b9-a8b4-de9d00339dda

import Mathlib
import Definitions.hex_72.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDel
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_54.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDelStatement
import Theorems.hex_22.hex_d9.Thm_GlobalTheory_CxForm_DelForm_isForm_del


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {M : Type} [TopologicalSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n) (α : A.Fld), A.IsForm α → A.IsForm (A.del α) := by
  first | exact @GlobalTheory.CxForm.DelForm.isForm_del | exact GlobalTheory.CxForm.DelForm.isForm_del | (intros; apply GlobalTheory.CxForm.DelForm.isForm_del <;> assumption)
end _root_.GlobalTheory.T
