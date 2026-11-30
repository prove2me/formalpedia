-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Sums.sum_log_div_sq_tail
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:02:25.61581+00:00
-- url     : https://prove2.me/submissions/993ad8ff-811e-4c07-bf28-dad0b0616f05

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe
import Theorems.hex_53.hex_15.Thm_Formalism_MainNotions_TwistedPlaces_Sums_ap_sum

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
theorem _root_.solution (T : Finset ℕ) (A : ℝ) (hA : 2 ≤ A) :
    ∑ l ∈ T.filter (fun l : ℕ => A ≤ (l : ℝ)), Real.log l / (l : ℝ) ^ 2 ≤ 4 * (Real.log A + 2) / A := by
  set c := ⌈A⌉₊ with hc
  have hcA : A ≤ (c : ℝ) := Nat.le_ceil A
  have hcA' : (c : ℝ) < A + 1 := Nat.ceil_lt_add_one (by linarith)
  have hc2 : 2 ≤ c := by
    have : (1 : ℝ) < c := by linarith
    exact_mod_cast this
  have hu : 1 ≤ c - 1 := by omega
  have hcast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have h := ap_sum (T.filter (fun l : ℕ => A ≤ (l : ℝ))) (c - 1) 1 hu le_rfl (by
    intro l hl
    simp only [Finset.mem_filter] at hl
    have : c ≤ l := Nat.ceil_le.mpr hl.2
    exact ⟨l - (c - 1), by omega⟩)
  rw [hcast] at h
  unfold frobeniusStickelbergerDetMulSigmaCube at h
  set u := (c : ℝ) - 1 with hu_def
  have hu1 : 1 ≤ u := by
    have : (2:ℝ) ≤ c := by exact_mod_cast hc2
    linarith
  have huA : u < A := by linarith
  have huA2 : A / 2 ≤ u := by linarith
  have hlogu : Real.log u ≤ Real.log A := Real.log_le_log (by linarith) huA.le
  have hlogu0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hA0 : 0 < A := by linarith
  simp only [Nat.cast_one, div_one] at h
  have h1 : Real.log u / u ^ 2 ≤ Real.log u / u := by
    apply div_le_div_of_nonneg_left hlogu0 (by linarith)
    nlinarith
  have h2 : (Real.log u + 2) / u ≤ (Real.log A + 2) / (A / 2) := by
    apply div_le_div₀ (by linarith) (by linarith) (by linarith) huA2
  have h3 : Real.log u / u ≤ (Real.log A + 2) / (A / 2) := by
    apply div_le_div₀ (by linarith) (by linarith) (by linarith) huA2
  have h4 : (Real.log A + 2) / (A / 2) = 2 * (Real.log A + 2) / A := by
    field_simp
  have h5 : 4 * (Real.log A + 2) / A = 2 * (Real.log A + 2) / A + 2 * (Real.log A + 2) / A := by ring
  linarith
end Formalism.MainNotions.TwistedPlaces.Sums
