-- Prove2me | solution 1 for GlobalTheory.LeviFactor.Model.glPart_inf_uPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:20:50.762824+00:00
-- url     : https://prove2.me/submissions/97b19af3-38b9-4412-a716-eabf0efa87f6

import Mathlib
import Definitions.hex_2b.hex_33.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_UPartBot
import Definitions.hex_bd.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NegNotMemSpecialLinearPartUnitaryOneOne
import Theorems.hex_69.hex_6b.Thm_GlobalTheory_RealIwasawa_eq_one_of_mul_mem_compact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.RealInd GlobalTheory.FlagMeas.Model
open GlobalTheory GlobalTheory.LeviFactor GlobalTheory.LeviFactor.Model
variable {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : Flag n a}
namespace GlobalTheory.LeviFactor.Model
theorem _root_.solution (hW : IsIsoFlag ε j W) : glPart ε W ⊓ uPart ε (W (Fin.last a)) = ⊥ := by
  refine eq_bot_iff.2 fun g ⟨h1, h2⟩ => ?_
  exact GlobalTheory.RealIwasawa.eq_one_of_mul_mem_compact hW g
    ⟨fun i y hy => by rw [(h2 y (hW.2.1 (Fin.le_last _) hy)).1, sub_self]; exact zero_mem _, h1.2⟩ _
    ((leviSub ε W).inv_mem h1.1.1) (by rw [mul_inv_cancel]; exact (compactSub ε).one_mem)
end GlobalTheory.LeviFactor.Model
