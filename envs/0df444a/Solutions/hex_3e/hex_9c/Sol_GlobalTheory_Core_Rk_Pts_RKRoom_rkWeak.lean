-- Prove2me | solution 1 for GlobalTheory.Core.Rk.Pts.RKRoom.rkWeak
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:09:44.793352+00:00
-- url     : https://prove2.me/submissions/d251819a-aaf1-4afe-9b08-75729ba74cbc

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Theorems.hex_6f.hex_ef.Thm_GlobalTheory_Core_Rk_Pts_SomeAt_mono
import Theorems.hex_a5.hex_72.Thm_GlobalTheory_Core_Rk_Pts_RKRoomOver_mono
import Theorems.hex_1f.hex_a2.Thm_GlobalTheory_Core_Rk_Pts_RKWeakOver_mono
import Theorems.hex_83.hex_17.Thm_GlobalTheory_Core_Rk_RK_share
import Theorems.hex_85.hex_ee.Thm_GlobalTheory_Core_Rk_room_le_and_share_le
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
variable {F : Pts}
namespace GlobalTheory.Core.Rk.Pts
namespace RKRoom
theorem _root_.solution {ε : ℝ} (h : F.RKRoom ε) (hε : 0 < ε) : F.RKWeak ε := by
  obtain ⟨CR, CT, h⟩ := h
  obtain ⟨x₁, hx₁⟩ := room_le_and_share_le hε CR
  exact ⟨CT, h.mono x₁ fun x hx i u h =>
    ⟨⟨le_trans (sub_le_sub_left (hx₁ x hx).1 _) h.1.1, h.1.2⟩, h.2.share (hx₁ x hx).2⟩⟩
end RKRoom
end GlobalTheory.Core.Rk.Pts
