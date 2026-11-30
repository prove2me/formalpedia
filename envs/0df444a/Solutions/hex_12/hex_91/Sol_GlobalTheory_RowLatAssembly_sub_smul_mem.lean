-- Prove2me | solution 1 for GlobalTheory.RowLatAssembly.sub_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:04:58.290579+00:00
-- url     : https://prove2.me/submissions/00a201c5-7c5e-4f2d-a7b3-01eebc904dd5

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_a8.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Ia
import Definitions.hex_80.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeInfIsotropicEqSumFractionalIdealSmul
import Theorems.hex_f3.hex_c9.Thm_GlobalTheory_RowLatAssembly_Xa_le_X
import Theorems.hex_e6.hex_95.Thm_GlobalTheory_RowLatAssembly_coefX_add
import Theorems.hex_99.hex_78.Thm_GlobalTheory_RowLatAssembly_coefX_smul
import Theorems.hex_5c.hex_0c.Thm_GlobalTheory_RowLatAssembly_mem_Xa_of_coefX_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.RowLatAssembly
open Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T : E}
namespace GlobalTheory.RowLatAssembly
theorem _root_.solution (F : FlagG S r T) (a : Fin r) {y w : S.V} (hy : y ∈ F.Xa (a.val + 1))
    (hw : w ∈ F.Xa (a.val + 1)) (hw1 : F.coefX w a = 1) :
    y - F.coefX y a • w ∈ F.Xa a.val := by
  have hyX := Xa_le_X F _ hy
  have hwX := Xa_le_X F _ hw
  apply mem_Xa_of_coefX_eq_zero F a (Submodule.sub_mem _ hy (Submodule.smul_mem _ _ hw))
  rw [sub_eq_add_neg, ← neg_smul, coefX_add F a hyX (Submodule.smul_mem _ _ hwX),
    coefX_smul F a _ hwX, hw1]
  ring
end GlobalTheory.RowLatAssembly
