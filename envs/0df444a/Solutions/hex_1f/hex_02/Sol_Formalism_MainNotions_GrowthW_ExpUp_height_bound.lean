-- Prove2me | solution 1 for Formalism.MainNotions.GrowthW.ExpUp.height_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:21:23.095072+00:00
-- url     : https://prove2.me/submissions/486a8da5-9682-4078-94e9-baf8b69b0da4

import Definitions.hex_4c.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_Growth
import Definitions.hex_ff.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_ExpUpper
import Theorems.hex_b6.hex_14.Thm_Formalism_MainNotions_GrowthW_ExpUp_entry_le_hsN
import Theorems.hex_98.hex_65.Thm_Formalism_MainNotions_GrowthW_ExpUp_one_le_hsN_exp
import Theorems.hex_42.hex_5b.Thm_Formalism_MainNotions_GrowthW_ExpUp_pow_entry_bound
import Theorems.hex_25.hex_a7.Thm_Formalism_MainNotions_GrowthW_ExpUp_entry_le_sum
import Theorems.hex_36.hex_95.Thm_Formalism_MainNotions_GrowthW_ExpUp_real_step
import Theorems.hex_9c.hex_3c.Thm_Formalism_FourierDecayAlt_P_B4_one_le_cast
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_37.hex_f2.Thm_PI_WUN_InLieN_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GrowthW Formalism.MainNotions.GrowthW.ExpUp
open Formalism.MainNotions.GrowthW
variable {m : ℕ}
namespace Formalism.MainNotions.GrowthW.ExpUp
theorem _root_.solution (hm : 0 < m) : ∀ h : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ X : Matrix (Fin m) (Fin m) ℂ, SUpper X →
    ∀ i j : Fin m, (j : ℕ) < i + h → ‖X i j‖ ≤ A * hsN (NormedSpace.exp X) ^ ((m + 1) ^ h) := by
  intro h
  induction h with
  | zero =>
    refine ⟨0, le_rfl, fun X hX i j hij => ?_⟩
    rw [hX i j (Fin.le_iff_val_le_val.2 (by omega)), norm_zero, zero_mul]
  | succ h ih =>
    obtain ⟨A, hA, hAX⟩ := ih
    refine ⟨2 + (m : ℝ) ^ (m + 1) * (1 + A) ^ (m + 1),
      add_nonneg zero_le_two (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by linarith) _)),
      fun X hX i j hij => ?_⟩
    have hN : 1 ≤ hsN (NormedSpace.exp X) := one_le_hsN_exp hm hX
    have hb : 0 ≤ A * hsN (NormedSpace.exp X) ^ ((m + 1) ^ h) :=
      mul_nonneg hA (pow_nonneg (by linarith) _)
    have hP := pow_entry_bound hX (h := h) hb (hAX X hX)
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    have hsum : ∑ q ∈ range m, ‖(X ^ (q + 1 + 1)) i j‖ ≤
        (m : ℝ) * ((m : ℝ) ^ m * (1 + A * hsN (NormedSpace.exp X) ^ ((m + 1) ^ h)) ^ (m + 1)) := by
      calc ∑ q ∈ range m, ‖(X ^ (q + 1 + 1)) i j‖
          ≤ ∑ _q ∈ range m, (m : ℝ) ^ m * (1 + A * hsN (NormedSpace.exp X) ^ ((m + 1) ^ h)) ^ (m + 1) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hq' : q < m := Finset.mem_range.1 hq
            refine (hP (q + 1) i j (by omega)).trans ?_
            exact mul_le_mul (pow_le_pow_right₀ hm1 (by omega))
              ((pow_le_pow_left₀ hb (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega)))
              (pow_nonneg hb _) (pow_nonneg (Nat.cast_nonneg _) _)
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hE := entry_le_hsN (NormedSpace.exp X) i j
    have hmain := entry_le_sum hX i j
    have he : (m + 1) ^ (h + 1) = (m + 1) ^ h * (m + 1) := pow_succ _ _
    rw [he]
    have hst := real_step (m := m) hN hA (Nat.one_le_pow _ _ (by omega) : 1 ≤ (m + 1) ^ h)
    linarith
end Formalism.MainNotions.GrowthW.ExpUp
