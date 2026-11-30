-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_lam_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:09:32.909056+00:00
-- url     : https://prove2.me/submissions/ef7cc5be-c008-4726-9555-7835d2a647f4

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Theorems.hex_6f.hex_fc.Thm_Formalism_MainNotions_S_Inh_amp_lam_lo
import Theorems.hex_c3.hex_e8.Thm_Formalism_MainNotions_S_Inh_amp_lam_hi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (k r N M : ℕ) (s s' : Fin (2 * r + k + 1)) (h : s < s') :
    (N : ℝ) ≤ amp_lam k r N M s - amp_lam k r N M s' := by
  have hlt : s.val < s'.val := h
  have hss : (s.val : ℝ) + 1 ≤ (s'.val : ℝ) := by exact_mod_cast hlt
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ (s.val : ℝ) := Nat.cast_nonneg _
  by_cases h1 : s.val < k - 1 <;> by_cases h2 : s'.val < k - 1
  · rw [amp_lam_lo k r N M s h1, amp_lam_lo k r N M s' h2]
    nlinarith [mul_nonneg hN (show (0 : ℝ) ≤ (s'.val : ℝ) - s.val - 1 by linarith)]
  · rw [amp_lam_lo k r N M s h1, amp_lam_hi k r N M s' h2]
    have hsk : (s.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show s.val ≤ k by omega)
    nlinarith [mul_nonneg hN (show (0 : ℝ) ≤ (k : ℝ) - s.val by linarith),
      mul_nonneg hN (show (0 : ℝ) ≤ (s'.val : ℝ) - 1 by linarith)]
  · omega
  · rw [amp_lam_hi k r N M s h1, amp_lam_hi k r N M s' h2]
    nlinarith [mul_nonneg hN (show (0 : ℝ) ≤ (s'.val : ℝ) - s.val - 1 by linarith)]
end Formalism.MainNotions.S.Inh
