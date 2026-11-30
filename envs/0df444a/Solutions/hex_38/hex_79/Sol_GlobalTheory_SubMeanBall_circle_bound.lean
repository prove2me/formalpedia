-- Prove2me | solution 1 for GlobalTheory.SubMeanBall.circle_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:52.0348+00:00
-- url     : https://prove2.me/submissions/4d7a779c-a713-4cfe-9fa8-4afe320ed8a6

import Mathlib
import Definitions.hex_80.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValueHolomorphicEllipsoid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
open GlobalTheory GlobalTheory.SubMeanBall
namespace GlobalTheory.SubMeanBall
theorem _root_.solution {g : ℕ} (φ : (Fin g → ℂ) → ℂ) (hφ : Differentiable ℂ φ) (w : Fin g → ℂ) :
    ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (‖φ 0‖ ^ 2) ≤
      ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (‖φ (circleMap 0 1 θ • w)‖ ^ 2) := by
  set h : ℂ → ℂ := fun t => φ (t • w) ^ 2 with hh
  have hd : Differentiable ℂ h := by
    intro t
    have : DifferentiableAt ℂ (fun t : ℂ => t • w) t :=
      (differentiableAt_id.smul_const w)
    exact ((hφ _).comp t this).pow 2
  have hmv : Real.circleAverage h 0 1 = h 0 :=
    circleAverage_of_differentiable_on_off_countable (s := ∅) Set.countable_empty
      hd.continuous.continuousOn (fun z _ => hd z)
  have h0 : h 0 = φ 0 ^ 2 := by simp [hh]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcont : Continuous fun θ : ℝ => h (circleMap 0 1 θ) :=
    hd.continuous.comp (continuous_circleMap 0 1)
  have hle : 2 * Real.pi * ‖φ 0‖ ^ 2 ≤
      ∫ θ in Set.Ioc 0 (2 * Real.pi), ‖φ (circleMap 0 1 θ • w)‖ ^ 2 := by
    have e1 : ‖φ 0‖ ^ 2 = (2 * Real.pi)⁻¹ * ‖∫ θ in (0:ℝ)..2 * Real.pi, h (circleMap 0 1 θ)‖ := by
      rw [← norm_pow, ← h0, ← hmv, Real.circleAverage_def, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hpi)]
    have e2 : ‖∫ θ in (0:ℝ)..2 * Real.pi, h (circleMap 0 1 θ)‖ ≤
        ∫ θ in (0:ℝ)..2 * Real.pi, ‖h (circleMap 0 1 θ)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hpi.le
    have e3 : (fun θ : ℝ => ‖h (circleMap 0 1 θ)‖) = fun θ => ‖φ (circleMap 0 1 θ • w)‖ ^ 2 := by
      funext θ; simp [hh, norm_pow]
    rw [e1, ← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul]
    refine e2.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_of_le hpi.le, e3]
  have hint : IntegrableOn (fun θ : ℝ => ‖φ (circleMap 0 1 θ • w)‖ ^ 2) (Set.Ioc 0 (2 * Real.pi)) := by
    have : Continuous fun θ : ℝ => ‖φ (circleMap 0 1 θ • w)‖ ^ 2 :=
      ((hφ.continuous.comp ((continuous_circleMap 0 1).smul continuous_const)).norm).pow 2
    exact this.integrableOn_Ioc
  rw [← ENNReal.ofReal_mul hpi.le, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun θ => by positivity)]
  exact ENNReal.ofReal_le_ofReal hle
end GlobalTheory.SubMeanBall
