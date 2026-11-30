-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Sums.sum_log_div_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:22:46.359556+00:00
-- url     : https://prove2.me/submissions/a94fc313-d4b4-47f6-bf7f-a2e456282bcc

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
    ∑ l ∈ T.filter (fun l : ℕ => 1 ≤ l ∧ (l : ℝ) ≤ Y), Real.log l / l ≤ (1 + Real.log Y) ^ 2 := by
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY
  calc ∑ l ∈ T.filter (fun l : ℕ => 1 ≤ l ∧ (l : ℝ) ≤ Y), Real.log l / l
      ≤ ∑ l ∈ T.filter (fun l : ℕ => 1 ≤ l ∧ (l : ℝ) ≤ Y), Real.log Y * ((l : ℝ))⁻¹ := by
        apply Finset.sum_le_sum
        intro l hl
        simp only [Finset.mem_filter] at hl
        have : (1 : ℝ) ≤ l := by exact_mod_cast hl.2.1
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith) hl.2.2) (by positivity)
    _ ≤ ∑ l ∈ Finset.Icc 1 ⌊Y⌋₊, Real.log Y * ((l : ℝ))⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (filter_sub_Icc T Y)
        intro l _ _
        positivity
    _ = Real.log Y * (harmonic ⌊Y⌋₊ : ℝ) := by
        rw [← Finset.mul_sum, harmonic_eq_sum_Icc]
        push_cast
        rfl
    _ ≤ Real.log Y * (1 + Real.log ⌊Y⌋₊) := by
        exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) hlogY
    _ ≤ Real.log Y * (1 + Real.log Y) := by
        have hf : (1 : ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hY)
        have : Real.log ⌊Y⌋₊ ≤ Real.log Y := Real.log_le_log (by linarith) (Nat.floor_le (by linarith))
        nlinarith
    _ ≤ (1 + Real.log Y) ^ 2 := by nlinarith
end Formalism.MainNotions.TwistedPlaces.Sums
