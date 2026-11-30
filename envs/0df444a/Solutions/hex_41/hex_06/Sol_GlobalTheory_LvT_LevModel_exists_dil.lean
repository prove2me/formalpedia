-- Prove2me | solution 1 for GlobalTheory.LvT.LevModel.exists_dil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:15:35.947281+00:00
-- url     : https://prove2.me/submissions/b4b8c804-240e-4dbb-b0eb-c551abe59f1f

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_c5.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_InfiniteGroup
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.LevModel
open Formalism.BasicNotions Classical
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}
namespace GlobalTheory.LvT.LevModel
theorem _root_.solution (a : Fˣ) (p : LocF.PP Lc n) : ∃ p', LocF.PP.IsDil (a : F) p p' := by
  refine ⟨⟨⟨p.1.L, fun x => (a : F) * p.1.f x⟩,
    { lat := p.2.lat
      add := fun x hx y hy => by
        show (a : F) * p.1.f (x + y) = (a : F) * p.1.f x + (a : F) * p.1.f y
        rw [p.2.add x hx y hy, mul_add]
      smul := fun c x hx => by
        show (a : F) * p.1.f (c • x) = Lc.res c * ((a : F) * p.1.f x)
        rw [p.2.smul c x hx, mul_left_comm]
      off := fun x hx => by
        show (a : F) * p.1.f x = 0
        rw [p.2.off x hx, mul_zero]
      ne := by
        obtain ⟨x, hx⟩ := p.2.ne
        exact ⟨x, mul_ne_zero a.ne_zero hx⟩ }⟩, rfl, fun x => rfl⟩
end GlobalTheory.LvT.LevModel
