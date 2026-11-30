-- Prove2me | solution 1 for P2M_GlobalTheory_GamMul_Hom_dg_one__076254377523
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:38:50.067131+00:00
-- url     : https://prove2.me/submissions/5a43aab4-a893-49f3-bb07-384e14ead2c1

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutLinPack
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutMulPut
import Definitions.hex_11.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUnipotentDetOneAndTrivial
import Theorems.hex_e6.hex_db.Thm_GlobalTheory_GamMul_Hom_toGL_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.Hom
variable {R : Type} [CommRing R]
namespace GlobalTheory.GamMul.Hom
theorem _root_.solution (n o p : ℕ) : dg n o (1 : GL (Fin p) R) = 1 := by
  unfold dg
  rw [Units.val_one]
  have e1 : (1 : Matrix (Fin n) (Fin n) R) - eye R n o o p + put n o o (1 : Matrix (Fin p) (Fin p) R) = 1 := by
    unfold eye; abel
  rw [e1]
  exact Units.ext (toGL_coe isUnit_one)
end GlobalTheory.GamMul.Hom
