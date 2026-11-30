-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.Nu.second_bound_arith_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:33:30.009036+00:00
-- url     : https://prove2.me/submissions/40e88f3a-79fd-4c39-950f-a7f682368e3b

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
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
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5 Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
namespace Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
theorem _root_.solution (g k W x b : ℝ) (hg : g ≤ x / 2) (hx : 0 < x) (hk : 1 ≤ k) (hW : x ^ 2 ≤ W) (hW1 : 1 ≤ W)
    (hb : 0 ≤ b) : g * (k ^ 2 * W) * (x * b * ((k * W) ^ 4)⁻¹) ≤ b / 2 := by
  have hk0 : 0 < k := by linarith
  have hW0 : 0 < W := by linarith
  have hP : 0 < (k * W) ^ 4 := by positivity
  have hq : 0 ≤ k ^ 2 * W * (x * b * ((k * W) ^ 4)⁻¹) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hx.le hb) (inv_nonneg.2 hP.le))
  have hk2 : 1 ≤ k ^ 2 := one_le_pow₀ hk
  have hW2 : 1 ≤ W ^ 2 := one_le_pow₀ hW1
  have hkW1 : 1 ≤ k ^ 2 * W ^ 2 := one_le_mul_of_one_le_of_one_le hk2 hW2
  have a1 : x ^ 2 * (k ^ 2 * W) ≤ W * (k ^ 2 * W) := mul_le_mul_of_nonneg_right hW (by positivity)
  have a2 : k ^ 2 * W ^ 2 ≤ (k * W) ^ 4 := by
    have := mul_le_mul_of_nonneg_left hkW1 (by positivity : (0 : ℝ) ≤ k ^ 2 * W ^ 2)
    nlinarith
  have key : x * (k ^ 2 * W * (x * b * ((k * W) ^ 4)⁻¹)) ≤ b := by
    rw [show x * (k ^ 2 * W * (x * b * ((k * W) ^ 4)⁻¹)) = x ^ 2 * k ^ 2 * W * b / (k * W) ^ 4 by
      rw [div_eq_mul_inv]; ring]
    rw [div_le_iff₀ hP]
    nlinarith [mul_le_mul_of_nonneg_right (le_trans a1 (by nlinarith : W * (k ^ 2 * W) ≤ (k * W) ^ 4)) hb]
  nlinarith [mul_le_mul_of_nonneg_right hg hq, key]
end Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
