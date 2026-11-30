-- Prove2me | solution 1 for GlobalTheory.exp_neg_and_log_pow_div_le_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:00:47.402241+00:00
-- url     : https://prove2.me/submissions/5943a9d4-4c62-4cf6-a358-1f2e55d14689

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpAndLogPowerLeLinear
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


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
theorem _root_.solution (d : ℕ) :
    ∃ C : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 →
      Real.exp (-(s ^ 2)⁻¹ / 3) ≤ C * s ∧ Real.log ((s ^ 2)⁻¹) ^ d / (s ^ 2)⁻¹ ≤ C * s := by
  refine ⟨3 + 2 ^ d * (d.factorial : ℝ), fun s hs hs1 => ⟨?_, ?_⟩⟩
  · have hpos : (0 : ℝ) ≤ 2 ^ d * (d.factorial : ℝ) := by positivity
    have hx : (0 : ℝ) < (s ^ 2)⁻¹ / 3 := by positivity
    have h1 : (s ^ 2)⁻¹ / 3 ≤ Real.exp ((s ^ 2)⁻¹ / 3) := by
      have := Real.add_one_le_exp ((s ^ 2)⁻¹ / 3)
      linarith
    have h2 : Real.exp (-(s ^ 2)⁻¹ / 3) ≤ 3 * s ^ 2 := by
      rw [neg_div, Real.exp_neg]
      calc (Real.exp ((s ^ 2)⁻¹ / 3))⁻¹ ≤ ((s ^ 2)⁻¹ / 3)⁻¹ := inv_anti₀ hx h1
        _ = 3 * s ^ 2 := by field_simp
    nlinarith [mul_nonneg hpos hs.le, mul_nonneg hs.le (sub_nonneg.2 hs1)]
  · have hl : 0 ≤ Real.log s⁻¹ := Real.log_nonneg ((one_le_inv₀ hs).2 hs1)
    have h1 : Real.log s⁻¹ ^ d / (d.factorial : ℝ) ≤ s⁻¹ := by
      have := Real.pow_div_factorial_le_exp (Real.log s⁻¹) hl d
      rwa [Real.exp_log (inv_pos.2 hs)] at this
    have hf : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast d.factorial_pos
    have h2 : Real.log s⁻¹ ^ d ≤ s⁻¹ * (d.factorial : ℝ) := (div_le_iff₀ hf).1 h1
    have h3 : Real.log ((s ^ 2)⁻¹) = 2 * Real.log s⁻¹ := by
      rw [← inv_pow, Real.log_pow]; norm_num
    rw [h3, mul_pow, div_inv_eq_mul]
    calc 2 ^ d * Real.log s⁻¹ ^ d * s ^ 2 ≤ 2 ^ d * (s⁻¹ * (d.factorial : ℝ)) * s ^ 2 := by
          gcongr
      _ = 2 ^ d * (d.factorial : ℝ) * s := by field_simp
      _ ≤ (3 + 2 ^ d * (d.factorial : ℝ)) * s := by nlinarith
end GlobalTheory
