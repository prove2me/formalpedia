-- Prove2me | solution 1 for GlobalTheory.T.holAtlas_del_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:33:16.461541+00:00
-- url     : https://prove2.me/submissions/c2eaf22e-4647-4046-b347-7e5987cd3508

import Mathlib
import Definitions.hex_76.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasDelFinsetSum
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_ef.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasDelFinsetSumStatement
import Theorems.hex_19.hex_08.Thm_GlobalTheory_CxForm_HolAtlas_del_finset_sum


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
theorem _root_.solution : ∀ {M : Type} [TopologicalSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n) {N : ℕ} (α : Fin N → A.Fld), (∀ j, A.IsForm (α j)) → A.del (∑ j, α j) = ∑ j, A.del (α j) := by
  first | exact @GlobalTheory.CxForm.HolAtlas.del_finset_sum | exact GlobalTheory.CxForm.HolAtlas.del_finset_sum | (intros; apply GlobalTheory.CxForm.HolAtlas.del_finset_sum <;> assumption)
end _root_.GlobalTheory.T
