-- Prove2me | solution 1 for GlobalTheory.MomN.mahler_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:13:48.95851+00:00
-- url     : https://prove2.me/submissions/ad225f2e-91d4-4f6b-83c4-0566a3c58818

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
import Theorems.hex_7b.hex_28.Thm_GlobalTheory_MomN_MahlerProd_mahler_eq
import Theorems.hex_53.hex_f6.Thm_GlobalTheory_MomN_MahlerProd_LJ_mul
import Theorems.hex_fa.hex_f2.Thm_GlobalTheory_MomN_MahlerProd_cop_Pn
import Theorems.hex_2a.hex_00.Thm_GlobalTheory_MomN_MahlerProd_BJ_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomN
open GlobalTheory.MomN.MahlerProd
open scoped ContDiff
namespace GlobalTheory.MomN
theorem _root_.solution (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (κ : Type) [Fintype κ] [DecidableEq κ]
    (v : κ → V) (F G : V → ℂ) (hF : ContDiff ℂ ⊤ F) (hG : ContDiff ℂ ⊤ G) (n : κ → ℕ) :
    mahler v (fun z => F z * G z) n = ∑ k ∈ Fintype.piFinset (fun i => Finset.range (n i + 1)),
      mahler v F k * mahler v G (fun i => n i - k i) := by
  have hF' : ContDiff ℂ ∞ F := hF.of_le le_top
  have hG' : ContDiff ℂ ∞ G := hG.of_le le_top
  rw [mahler_eq, LJ_mul v _ F G hF' hG', cop_Pn, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [BJ_rename, ← mahler_eq, ← mahler_eq]
end GlobalTheory.MomN
