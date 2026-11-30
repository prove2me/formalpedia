-- Prove2me | solution 1 for P2M_GlobalTheory_GamMul_Hom_shuf_zero__176b87467e03
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:38:52.265534+00:00
-- url     : https://prove2.me/submissions/da9dff0b-b962-4b95-be70-f2076a518455

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutLinPack
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutMulPut
import Definitions.hex_11.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUnipotentDetOneAndTrivial
import Theorems.hex_e6.hex_db.Thm_GlobalTheory_GamMul_Hom_toGL_coe
import Theorems.hex_0a.hex_83.Thm_GlobalTheory_GamMul_put_lin_pack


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
theorem _root_.solution (n : ℕ) : shuf R n 0 = 1 := by
  unfold shuf
  have h1 := (put_lin_pack R n 0 0 0 0).2.2.2.2.2.1
  have h2 := (put_lin_pack R n n 0 0 0).2.2.2.2.2.2.1 (1 : Matrix (Fin 0) (Fin 0) R) (Or.inl rfl)
  rw [Nat.sub_zero]
  change toGL (eye R n 0 0 n + put n n 0 (1 : Matrix (Fin 0) (Fin 0) R)) = 1
  rw [h1, h2, add_zero]
  exact Units.ext (toGL_coe isUnit_one)
end GlobalTheory.GamMul.Hom
