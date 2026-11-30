-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Sums.sum_log_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T18:30:24.419809+00:00
-- url     : https://prove2.me/submissions/e2d35bc3-251d-4ea3-8fc6-42bd47aa0867

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe
import Theorems.hex_e7.hex_dd.Thm_Formalism_MainNotions_TwistedPlaces_Sums_filter_sub_Icc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Sums
open Real Finset
namespace Formalism.MainNotions.TwistedPlaces.Sums
theorem _root_.solution (T : Finset ℕ) (Y : ℝ) (hY : 1 ≤ Y) :
    ∑ l ∈ T.filter (fun l : ℕ => 1 ≤ l ∧ (l : ℝ) ≤ Y), Real.log l ≤ Y * Real.log Y := by
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY
  have h1 : ∑ l ∈ T.filter (fun l : ℕ => 1 ≤ l ∧ (l : ℝ) ≤ Y), Real.log l ≤
      (T.filter (fun l : ℕ => 1 ≤ l ∧ (l : ℝ) ≤ Y)).card • Real.log Y := by
    apply Finset.sum_le_card_nsmul
    intro l hl
    simp only [Finset.mem_filter] at hl
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl.2.1
    exact Real.log_le_log (by linarith) hl.2.2
  have h2 : ((T.filter (fun l : ℕ => 1 ≤ l ∧ (l : ℝ) ≤ Y)).card : ℝ) ≤ Y := by
    have := Finset.card_le_card (filter_sub_Icc T Y)
    rw [Nat.card_Icc] at this
    have h3 : ((T.filter (fun l : ℕ => 1 ≤ l ∧ (l : ℝ) ≤ Y)).card : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by
      exact_mod_cast (by omega : (T.filter (fun l : ℕ => 1 ≤ l ∧ (l : ℝ) ≤ Y)).card ≤ ⌊Y⌋₊)
    exact h3.trans (Nat.floor_le (by linarith))
  rw [nsmul_eq_mul] at h1
  nlinarith
end Formalism.MainNotions.TwistedPlaces.Sums
