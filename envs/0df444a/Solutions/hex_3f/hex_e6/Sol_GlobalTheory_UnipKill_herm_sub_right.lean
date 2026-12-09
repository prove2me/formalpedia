-- Prove2me | solution 1 for GlobalTheory.UnipKill.herm_sub_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T20:37:12.125137+00:00
-- url     : https://prove2.me/submissions/f3a109c2-b9ac-46e0-9c7e-f5984c3db7cb

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Theorems.hex_02.hex_a0.Thm_GlobalTheory_UnipKill_herm_add_right
import Theorems.hex_88.hex_8d.Thm_GlobalTheory_UnipKill_herm_neg_right
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_1a.hex_33.Thm_GlobalTheory_HermModel_herm_add_right
import Theorems.hex_d9.hex_68.Thm_GlobalTheory_SelfCube_herm_add_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnipKill
noncomputable section
open ReciprocityTheory.ChartRestriction.G.FD NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
variable (G : Matrix (Fin N) (Fin N) E)
namespace GlobalTheory.UnipKill
theorem _root_.solution (x y y' : Fin N → E) : herm G x (y - y') = herm G x y - herm G x y' := by
  rw [sub_eq_add_neg, herm_add_right, herm_neg_right, sub_eq_add_neg]
end GlobalTheory.UnipKill
