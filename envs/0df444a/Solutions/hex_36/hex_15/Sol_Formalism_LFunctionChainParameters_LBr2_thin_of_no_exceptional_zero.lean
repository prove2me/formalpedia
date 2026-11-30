-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LBr2.thin_of_no_exceptional_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:00:26.028053+00:00
-- url     : https://prove2.me/submissions/b52b75d1-e2e7-4340-8514-fe6fe5a55c0d

import Definitions.hex_7e.hex_8e.Def_Formalism_SizeWindowBrackets_SmoothedRemainderRealIntegralFormula
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_37.hex_65.Def_Formalism_LandauZeroFreeBounds_SiegelWalfiszAPOfSiegelLower
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Theorems.hex_3a.hex_c7.Thm_Formalism_LFunctionChainParameters_LBr2_thin_num
import Theorems.hex_84.hex_a0.Thm_Formalism_LFunctionChainParameters_LBr2_smooth_weight_general

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Filter Topology ArithmeticFunction DirichletCharacter
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LBr2
open Formalism Formalism.D5 Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LHost Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
  Formalism.LFunctionChainParameters.LChain2
namespace Formalism.LFunctionChainParameters.LBr2
theorem _root_.solution : ThinOfNoExc := by
  intro hP hRS hD hR ε c₁ hε hc₁ hc₁'
  obtain ⟨A, hA, hS⟩ := smooth_weight_general hP hRS hD hR c₁ hc₁ hc₁'
  obtain ⟨x1, hN⟩ := thin_num ε (c₁ / 16) A hε (by positivity) hA
  obtain ⟨x2, hx2⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (by positivity : 0 < ε / 3)).eventually_ge_atTop (5 : ℝ))
  refine ⟨max x1 x2, fun x hx q _ χ hχ hE hq y hy => ?_⟩
  have h5 : 5 ≤ x ^ (ε / 3) := hx2 x (le_trans (le_max_right _ _) hx)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = x ^ (ε / 3) := ⟨_, rfl⟩
  rw [← hX] at h5 hy
  have hexp : X + 1 ≤ Real.exp X := Real.add_one_le_exp X
  have hy2 : 2 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hlogy : X / 2 ≤ Real.log y := by
    have h4 : Real.log (Real.exp X / 3) ≤ Real.log y := Real.log_le_log (by positivity) hy
    rw [Real.log_div (Real.exp_pos X).ne' (by norm_num), Real.log_exp] at h4
    linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hnum := hN x (le_trans (le_max_left _ _) hx) (Real.log q + 2) (Real.log y) (by linarith) (by linarith)
    (by rw [← hX]; exact hlogy)
  calc ‖Gchi χ y‖ ≤ A * y * (Real.log q + 2 + Real.sqrt (Real.log y) + Real.log y) ^ 3 *
        Real.exp (-(c₁ / 16) * Real.log y / (Real.log q + 2 + Real.sqrt (Real.log y))) := hS q χ hχ hE y hy2
    _ = y * (A * (Real.log q + 2 + Real.sqrt (Real.log y) + Real.log y) ^ 3 *
        Real.exp (-(c₁ / 16) * Real.log y / (Real.log q + 2 + Real.sqrt (Real.log y)))) := by ring
    _ ≤ y * Real.exp (-(c₁ / 16 / 16) * x ^ (ε / 8)) := mul_le_mul_of_nonneg_left hnum hy0.le
    _ = y * Real.exp (-(c₁ / 256) * x ^ (ε / 8)) := by
        congr 2
        ring
end Formalism.LFunctionChainParameters.LBr2
