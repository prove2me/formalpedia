-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums.log_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:03:49.572667+00:00
-- url     : https://prove2.me/submissions/dbf34c3c-c69e-4b7e-af76-b4cc89f72540

import Mathlib
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
open Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums
namespace Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums
theorem _root_.solution (x : ℝ) (hx : 1 ≤ x) :
    Real.log (x + 1) / (x + 1) ^ 2 ≤
      (Real.log x + 2) / x - (Real.log (x + 1) + 2) / (x + 1) := by
  have hx0 : 0 < x := by linarith
  have hxne : x ≠ 0 := hx0.ne'
  have hL : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
  have hl : Real.log (x + 1) ≤ Real.log x + 1 / x := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < x + 1) hx0)
    rw [Real.log_div (by linarith : (0 : ℝ) < x + 1).ne' hxne] at h1
    have e : (x + 1) / x = 1 + 1 / x := by rw [add_div, div_self hxne]
    linarith
  have hx1 : x + 1 ≠ 0 := (by linarith : (0 : ℝ) < x + 1).ne'
  have e : (Real.log x + 2) / x - (Real.log (x + 1) + 2) / (x + 1) - Real.log (x + 1) / (x + 1) ^ 2
      = (Real.log x - Real.log (x + 1) + 1 / x) / x + Real.log (x + 1) / (x * (x + 1) ^ 2)
        + (x - 1) / (x ^ 2 * (x + 1)) := by
    field_simp <;> ring
  have t1 : 0 ≤ (Real.log x - Real.log (x + 1) + 1 / x) / x := div_nonneg (by linarith) hx0.le
  have t2 : 0 ≤ Real.log (x + 1) / (x * (x + 1) ^ 2) :=
    div_nonneg hL (mul_nonneg hx0.le (sq_nonneg (x + 1)))
  have t3 : 0 ≤ (x - 1) / (x ^ 2 * (x + 1)) :=
    div_nonneg (by linarith) (mul_nonneg (sq_nonneg x) (by linarith))
  linarith
end Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums
