-- Prove2me | solution 1 for GlobalTheory.Chamber.LanglandsFourier.gamP_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:26:50.710033+00:00
-- url     : https://prove2.me/submissions/868a4427-1c8f-4b46-bb71-edefb8472378

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_18.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaIntegralAlternatingSumStatement
import Definitions.hex_06.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaFunctionBoundedSupportStatement
import Definitions.hex_89.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsilonAlternatingSumZero
import Theorems.hex_36.hex_d6.Thm_GlobalTheory_Chamber_LanglandsFourier_gamP_smul
import Theorems.hex_ab.hex_c5.Thm_GlobalTheory_T_gamma_function_bounded_support


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.LanglandsFourier
variable {k : ℕ}
namespace GlobalTheory.Chamber.LanglandsFourier
theorem _root_.solution (P R : Finset (SV k)) (hP : IsPar P) (hR : R ⊆ P) (H : A0 k) (hH : H ∈ aMQ (aP P) R)
    (h0 : H ≠ 0) : gamP P R 0 H = 0 := by
  obtain ⟨C, hC⟩ := GlobalTheory.T.gamma_function_bounded_support k P R 0 hP hR
  by_contra hne
  have hn : 0 < ‖H‖ := norm_pos_iff.2 h0
  set c : ℝ := (|C| + 1) / ‖H‖ with hc
  have cpos : 0 < c := div_pos (by positivity) hn
  have := hC (c • H) (Submodule.smul_mem _ _ hH) (by rwa [gamP_smul _ _ _ cpos])
  rw [norm_smul, Real.norm_of_nonneg cpos.le, hc, div_mul_cancel₀ _ hn.ne'] at this
  linarith [le_abs_self C]
end GlobalTheory.Chamber.LanglandsFourier
