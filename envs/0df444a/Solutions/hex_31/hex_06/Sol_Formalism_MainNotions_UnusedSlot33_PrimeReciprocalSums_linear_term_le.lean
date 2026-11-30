-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums.linear_term_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:03:45.619973+00:00
-- url     : https://prove2.me/submissions/b0477508-c459-434b-b4a3-e9a0d06ab89d

import Mathlib
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Theorems.hex_72.hex_5c.Thm_Formalism_MainNotions_UnusedSlot33_PrimeReciprocalSums_log_n_ge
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
theorem _root_.solution (e : ℕ) (he : 2 ≤ e) (m : ℕ) (hm4 : 4 ≤ m) (J Y : ℝ)
    (hJ : 1 ≤ J) (hY : 3 ≤ Y) (hmJ : 4 * ((2 ^ e : ℕ) : ℝ) ≤ m * J) :
    2 * (4 / 3 * Real.log Y / (m : ℝ) * (1 + Real.log Y)) ≤
      100 * J * Real.log (((2 ^ e : ℕ) : ℝ) * Y) ^ 2 / ((2 ^ e : ℕ) : ℝ) := by
  set n : ℝ := ((2 ^ e : ℕ) : ℝ) with hn
  have hn4 : (4 : ℝ) ≤ n := by
    have : 4 ≤ 2 ^ e := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
    rw [hn]
    exact_mod_cast this
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  have hm0 : (0 : ℝ) < m := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hLn := log_n_ge e he
  rw [← hn] at hLn
  have hl2 := Real.log_two_gt_d9
  have hY0 : 0 < Y := by linarith
  have hy0 : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hM : Real.log (n * Y) = Real.log n + Real.log Y := Real.log_mul hn0.ne' hY0.ne'
  have hyM : Real.log Y ≤ Real.log (n * Y) := by linarith
  have hM1 : 1 ≤ Real.log (n * Y) := by linarith
  have hq : Real.log Y * (1 + Real.log Y) ≤ 2 * Real.log (n * Y) ^ 2 := by
    nlinarith [mul_le_mul hyM hyM hy0 (by linarith), mul_le_mul_of_nonneg_left hM1 (by linarith : (0 : ℝ) ≤ Real.log (n * Y))]
  rw [show (2 : ℝ) * (4 / 3 * Real.log Y / (m : ℝ) * (1 + Real.log Y))
      = (8 / 3 * (Real.log Y * (1 + Real.log Y))) / (m : ℝ) by ring]
  rw [le_div_iff₀ hn0, div_mul_eq_mul_div, div_le_iff₀ hm0]
  have hM0 : 0 ≤ Real.log (n * Y) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hq hn0.le, mul_nonneg hM0 (sub_nonneg.mpr hmJ),
    mul_nonneg hM0 (mul_nonneg hm0.le (by linarith : (0 : ℝ) ≤ J))]
end Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums
