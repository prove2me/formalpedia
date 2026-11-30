-- Prove2me | solution 1 for GlobalTheory.T.schwartz_family_pairing_integral_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:11:17.447513+00:00
-- url     : https://prove2.me/submissions/75c70365-b77e-46cf-a513-96128a185b16

import Mathlib
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyPairingIntegralCommute
import Mathlib
import Definitions.hex_d2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyPairingIntegralCommuteStatement
import Theorems.hex_b9.hex_19.Thm_GlobalTheory_clm_integral_exchange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (μ : Measure W) (T : SchwartzMap V ℂ →L[ℂ] ℂ) (Φ : W → SchwartzMap V ℂ), Continuous Φ →
    (∀ k n : ℕ, ∃ C : ℝ, ∀ w x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (Φ w) x‖ ≤ C * (1 + ‖w‖) ^ n) →
    ∀ φ : W → ℂ, AEStronglyMeasurable φ μ → (∀ n : ℕ, Integrable (fun w => (1 + ‖w‖) ^ n * ‖φ w‖) μ) →
    ∀ h : SchwartzMap V ℂ, (∀ (n : ℕ) (x : V), iteratedFDeriv ℝ n h x = ∫ w, φ w • iteratedFDeriv ℝ n (Φ w) x ∂μ) →
    T h = ∫ w, φ w * T (Φ w) ∂μ := by
  first | exact @GlobalTheory.clm_integral_exchange | exact GlobalTheory.clm_integral_exchange | (intros; apply GlobalTheory.clm_integral_exchange <;> assumption)
end _root_.GlobalTheory.T
