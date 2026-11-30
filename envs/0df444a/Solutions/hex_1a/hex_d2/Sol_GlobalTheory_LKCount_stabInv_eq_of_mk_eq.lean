-- Prove2me | solution 1 for GlobalTheory.LKCount.stabInv_eq_of_mk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:50:03.368981+00:00
-- url     : https://prove2.me/submissions/b5b4fc6c-10de-42d9-bc99-96cb14f49e8a

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerMassMapConj
import Theorems.hex_fb.hex_cd.Thm_GlobalTheory_LKCount_stabInv_mul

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
open GlobalTheory GlobalTheory.LKCount
variable {H : Type} [Group H]
namespace GlobalTheory.LKCount
theorem _root_.solution (A B : Subgroup H) {x y : H}
    (h : DoubleCoset.mk A B x = DoubleCoset.mk A B y) : stabInv A B x = stabInv A B y := by
  obtain ⟨a, ha, b, hb, rfl⟩ := (DoubleCoset.eq _ _ _ _).1 h
  exact (stabInv_mul A B x ha hb).symm
end GlobalTheory.LKCount
