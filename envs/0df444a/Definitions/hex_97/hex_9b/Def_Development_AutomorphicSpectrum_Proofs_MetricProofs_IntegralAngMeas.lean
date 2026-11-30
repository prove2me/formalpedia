-- Prove2me | Definitions.hex_97.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralAngMeas
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralAngMeas
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T08:56:09.91714+00:00
-- url     : https://prove2.me/theorems/979b70a7-506f-4338-ba99-ba99fa594bc8
-- title:
--   Integral Ang Meas
-- statement:
--   Definitions and structural lemmas for Integral Ang Meas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IntegralAngMeas.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.Flat
open MeasureTheory Real
def punct {n : ℕ} (R : ℝ) : Set (Fin n → ℂ) := {z | ∀ i, z i ≠ 0 ∧ ‖z i‖ < R}
def pker (ρ : ℝ) (w : ℂ) (t : ℝ) : ℝ := poissonKernel 0 w (circleMap 0 ρ t)
def angMeas : Measure ℝ := ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Set.Ioc 0 (2 * π))
instance : IsProbabilityMeasure angMeas := ⟨by
  have h : (0 : ℝ) < 2 * π := by positivity
  simp only [angMeas, Measure.smul_apply, Measure.restrict_apply, MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ioc, sub_zero, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ h.ne', ENNReal.ofReal_one]⟩
def torusPt {n : ℕ} (ρ : ℝ) (θ : Fin n → ℝ) : Fin n → ℂ := fun i => circleMap 0 ρ (θ i)
def polyPoisson {n : ℕ} (ρ : ℝ) (h : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : ℝ :=
  ∫ θ, (∏ i, pker ρ (z i) (θ i)) * h (torusPt ρ θ) ∂(Measure.pi fun _ : Fin n => angMeas)
def SepHarm {n : ℕ} (R : ℝ) (f : (Fin n → ℂ) → ℝ) : Prop :=
  ∀ z ∈ punct R, ∀ i, InnerProductSpace.HarmonicAt (fun t : ℂ => f (Function.update z i t)) (z i)
end GlobalTheory.CompanionTheory.Ar.PB.Flat


