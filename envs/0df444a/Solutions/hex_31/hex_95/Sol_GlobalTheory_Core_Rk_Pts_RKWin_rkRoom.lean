-- Prove2me | solution 1 for GlobalTheory.Core.Rk.Pts.RKWin.rkRoom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:16:41.895582+00:00
-- url     : https://prove2.me/submissions/eb55b562-1913-4062-b2f4-07ff8774f094

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Theorems.hex_6f.hex_ef.Thm_GlobalTheory_Core_Rk_Pts_SomeAt_mono
import Theorems.hex_a5.hex_72.Thm_GlobalTheory_Core_Rk_Pts_RKRoomOver_mono
import Theorems.hex_1f.hex_a2.Thm_GlobalTheory_Core_Rk_Pts_RKWeakOver_mono
import Theorems.hex_89.hex_f9.Thm_GlobalTheory_Core_Rk_f_mul_k_pos
import Theorems.hex_a8.hex_9f.Thm_GlobalTheory_Core_Rk_le_log_alt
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
namespace RKWin
theorem _root_.solution {ε : ℝ} (h : F.RKWin) (CR CT x₁ : ℝ) (hb : ∀ x, x₁ ≤ x → ∀ (i : F.Ix x) u,
    2 * Real.log ((F.D x i).mem u).A.GamP ≤ CR * x ^ ε * (((F.D x i).R.f : ℝ) * (F.D x i).R.k) ∧
      Real.log (((F.D x i).mem u).A.T : ℝ) ≤ CT * (F.D x i).R.m * x ^ ε) : F.RKRoom ε := by
  refine ⟨CR, CT, SomeAt.mono h x₁ fun x hx i u h => ⟨⟨le_trans ?_ (le_log_alt _ u), (hb x hx i u).2⟩, h⟩⟩
  have := (div_le_iff₀ (f_mul_k_pos (F.D x i).R)).2 (hb x hx i u).1
  linarith
end RKWin
end GlobalTheory.Core.Rk.Pts
