-- Prove2me | solution 1 for GlobalTheory.Core.Rk.Pts.RKWeakOver.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:37:56.614404+00:00
-- url     : https://prove2.me/submissions/e110394b-e543-48dc-a9ad-1653daff4db6

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Theorems.hex_6f.hex_ef.Thm_GlobalTheory_Core_Rk_Pts_SomeAt_mono
import Theorems.hex_a5.hex_72.Thm_GlobalTheory_Core_Rk_Pts_RKRoomOver_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_9e.hex_a1.Thm_GlobalTheory_Core_Rk_PhiInt_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions
open GlobalTheory.Core.Rk.Pts
variable (F : Pts)
variable {F}
namespace GlobalTheory.Core.Rk.Pts
namespace RKWeakOver
theorem _root_.solution {ε : ℝ} {Tr Tr' : ℝ → D7 → Prop} (h : F.RKWeakOver Tr ε) (hT : ∀ x D, Tr x D → Tr' x D) :
    F.RKWeakOver Tr' ε := by
  obtain ⟨CT, h⟩ := h
  exact ⟨CT, h.mono 0 fun x _ _ _ ⟨D', u', h1, h2⟩ => ⟨D', u', hT x D' h1, h2⟩⟩
end RKWeakOver
end GlobalTheory.Core.Rk.Pts
