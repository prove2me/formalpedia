-- Prove2me | solution 1 for NullConeClock.spectral_minimizes
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T21:35:51.808623+00:00
-- url     : https://prove2.me/submissions/3ba1a1b0-e486-41ad-a5d7-df3c9ef19061

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_17.hex_68.Thm_ChandrasekaranNullCone_clock_minimizer_5_5

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace ClockBoostProof1
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def spectralEnergy (μ : Measure X) (u : X → ℝ) (φ : Lp ℂ 2 μ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (u x) * ‖φ x‖ₑ ^ 2 ∂μ

theorem integral_sq_enorm (f : Lp ℂ 2 μ) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.enorm_def]
  simpa [ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := ⇑f) (p := 2) (by norm_num)).symm

theorem integral_sq_sub (f g : Lp ℂ 2 μ) :
    (∫⁻ x, ‖f x - g x‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (‖f - g‖ ^ 2) := by
  rw [← integral_sq_enorm]
  exact lintegral_congr_ae ((Lp.coeFn_sub f g).mono fun x hx =>
    congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) hx.symm)

end
end ClockBoostProof1

open ClockBoostProof1

theorem solution {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} (hu : Measurable u) (hu0 : ∀ x, 0 ≤ u x)
    {L : ℝ} (hL : 0 < L) (ω trial cut : Lp ℂ 2 μ)
    (damped : ∀ᵐ x ∂μ, cut x = ((L / (L + u x) : ℝ) : ℂ) * ω x)
    (finite : (∫⁻ x, ENNReal.ofReal (u x) * ‖trial x‖ₑ ^ 2 ∂μ) ≠ ∞) :
    (∫⁻ x, ENNReal.ofReal (u x) * ‖cut x‖ₑ ^ 2 ∂μ) ≠ ∞ ∧
    ‖cut - ω‖ ^ 2 + ((∫⁻ x, ENNReal.ofReal (u x) * ‖cut x‖ₑ ^ 2 ∂μ)).toReal / L ≤
      ‖trial - ω‖ ^ 2 + ((∫⁻ x, ENNReal.ofReal (u x) * ‖trial x‖ₑ ^ 2 ∂μ)).toReal / L := by
  change spectralEnergy μ u trial ≠ ∞ at finite
  change spectralEnergy μ u cut ≠ ∞ ∧
    ‖cut - ω‖ ^ 2 + (spectralEnergy μ u cut).toReal / L ≤
      ‖trial - ω‖ ^ 2 + (spectralEnergy μ u trial).toReal / L
  let damp : X → ℂ := fun x => ((L / (L + u x) : ℝ) : ℂ) * ω x
  have dist_eq : (∫⁻ x, ‖damp x - ω x‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (‖cut - ω‖ ^ 2) := by
    rw [← integral_sq_sub]
    exact lintegral_congr_ae (damped.mono fun x hx => by simp [damp, hx])
  have energy_eq : (∫⁻ x, ENNReal.ofReal (u x) * ‖damp x‖ₑ ^ 2 ∂μ) =
      spectralEnergy μ u cut :=
    lintegral_congr_ae (damped.mono fun x hx => by simp [damp, hx])
  have min := ChandrasekaranNullCone.clock_minimizer_5_5 μ u hu hu0 L hL ω trial
    (Lp.aestronglyMeasurable ω).aemeasurable (Lp.aestronglyMeasurable trial).aemeasurable
  change (∫⁻ x, ‖damp x - ω x‖ₑ ^ 2 ∂μ) + _ * (∫⁻ x, _ * ‖damp x‖ₑ ^ 2 ∂μ) ≤
    (∫⁻ x, ‖trial x - ω x‖ₑ ^ 2 ∂μ) + _ * spectralEnergy μ u trial at min
  rw [dist_eq, energy_eq, integral_sq_sub] at min
  have upper : ENNReal.ofReal (‖trial - ω‖ ^ 2) +
      ENNReal.ofReal (1 / L) * spectralEnergy μ u trial ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top finite⟩
  have lower := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top upper min)
  have hcut : spectralEnergy μ u cut ≠ ∞ := by
    intro h
    exact lower.2 (by rw [h, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))])
  refine ⟨hcut, ?_⟩
  have real_min := ENNReal.toReal_mono upper min
  rw [ENNReal.toReal_add lower.1 lower.2,
    ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top finite)]
    at real_min
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (show 0 ≤ 1 / L by positivity)] at real_min
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_one, mul_comm] using real_min
