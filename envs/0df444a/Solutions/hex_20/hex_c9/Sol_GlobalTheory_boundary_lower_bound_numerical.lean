-- Prove2me | solution 1 for GlobalTheory.boundary_lower_bound_numerical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:57:21.329141+00:00
-- url     : https://prove2.me/submissions/7083eece-4a0c-4d2d-b8f4-6cb296bd6639

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_d4.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundLogRatioUnit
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
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ C : ℝ, 1 ≤ C → ∃ C' : ℝ, ∀ B s x h : ℝ, 2 ≤ B → 0 < s → s ≤ 1 → -C ≤ x →
      s * x - C * Real.log (2 + C + x) - C * Real.log (B / s) - C ≤ h →
      -(C' * Real.log (B / s)) ≤ h := by
  intro C hC
  have hC0 : 0 < C := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlC : 0 ≤ Real.log C := Real.log_nonneg hC
  refine ⟨2 * C + (2 + C + C * Real.log C) / Real.log 2, ?_⟩
  intro B s x h hB hs hs1 hx hh
  have hy : 0 < 2 + C + x := by linarith
  have hB0 : 0 < B := by linarith
  have hL : Real.log (B / s) = Real.log B - Real.log s := Real.log_div hB0.ne' hs.ne'
  have hlogs : Real.log s ≤ 0 := Real.log_nonpos hs.le hs1
  have hlogB : Real.log 2 ≤ Real.log B := Real.log_le_log (by norm_num) hB
  have hL2 : Real.log 2 ≤ Real.log (B / s) := by linarith
  have h1 : Real.log ((2 + C + x) * s / C) ≤ (2 + C + x) * s / C - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) hC0.ne', Real.log_mul hy.ne' hs.ne'] at h1
  have h2 : C * (Real.log (2 + C + x) + Real.log s - Real.log C) ≤ (2 + C + x) * s - C := by
    calc _ ≤ C * ((2 + C + x) * s / C - 1) := mul_le_mul_of_nonneg_left h1 hC0.le
      _ = _ := by field_simp
  have hK : 0 ≤ 2 + C + C * Real.log C := by positivity
  have h3 : 2 + C + C * Real.log C ≤
      (2 + C + C * Real.log C) / Real.log 2 * Real.log (B / s) := by
    calc _ = (2 + C + C * Real.log C) / Real.log 2 * Real.log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hL2 (by positivity)
  have h4 : C * (-Real.log s) ≤ C * Real.log (B / s) :=
    mul_le_mul_of_nonneg_left (by linarith) hC0.le
  have h5 : (2 + C) * s ≤ 2 + C := mul_le_of_le_one_right (by linarith) hs1
  nlinarith
end GlobalTheory
