-- Prove2me | solution 1 for GlobalTheory.schwartz_functional_integral_exchange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:07:58.999911+00:00
-- url     : https://prove2.me/submissions/45d202b4-9910-4c04-8849-a504d001b743

import Mathlib
import Definitions.hex_88.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousAtOfPointwiseOfBounded
import Definitions.hex_23.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierModulatedSchwartzBoundsStatement
import Definitions.hex_43.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFourierSuperpositionStatement
import Definitions.hex_c9.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivWeightedIntegralStatement
import Definitions.hex_d2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyPairingIntegralCommuteStatement
import Definitions.hex_8f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TemperedFunctionalVanishMul
import Theorems.hex_15.hex_69.Thm_GlobalTheory_continuous_iteratedFDeriv_apply_schwartz
import Theorems.hex_22.hex_a3.Thm_GlobalTheory_T_iteratedFDeriv_weighted_integral
import Theorems.hex_0a.hex_13.Thm_GlobalTheory_T_schwartz_family_pairing_integral_commute


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (μ : Measure W) (T : SchwartzMap V ℂ →L[ℂ] ℂ) (Φ : W → SchwartzMap V ℂ), Continuous Φ →
    (∀ k n : ℕ, ∃ C : ℝ, ∀ w x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (Φ w) x‖ ≤ C * (1 + ‖w‖) ^ n) →
    ∀ φ : W → ℂ, AEStronglyMeasurable φ μ → (∀ n : ℕ, Integrable (fun w => (1 + ‖w‖) ^ n * ‖φ w‖) μ) →
    ∀ h : SchwartzMap V ℂ, (∀ x, h x = ∫ w, φ w * Φ w x ∂μ) → T h = ∫ w, φ w * T (Φ w) ∂μ := by
  intro V _ _ _ W _ _ _ _ _ μ T Φ hΦ hb φ hφ hmom h hh
  refine GlobalTheory.T.schwartz_family_pairing_integral_commute μ T Φ hΦ hb φ hφ hmom h (fun n x => ?_)
  have hfun : (⇑h) = fun y => ∫ w, φ w * Φ w y ∂μ := funext hh
  rw [hfun]
  refine GlobalTheory.T.iteratedFDeriv_weighted_integral μ Φ φ (fun m => ?_) (fun m y => ?_) n x
  · obtain ⟨C, hC⟩ := hb 0 m
    refine ⟨fun w => |C| * ((1 + ‖w‖) ^ m * ‖φ w‖), (hmom m).const_mul _, fun w y => ?_⟩
    have := hC w y
    simp only [pow_zero, one_mul] at this
    calc ‖φ w‖ * ‖iteratedFDeriv ℝ m (Φ w) y‖ ≤ ‖φ w‖ * (|C| * (1 + ‖w‖) ^ m) :=
          mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) (norm_nonneg _)
      _ = _ := by ring
  · exact hφ.smul ((continuous_iteratedFDeriv_apply_schwartz m y).comp hΦ).aestronglyMeasurable
end GlobalTheory
