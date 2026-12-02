-- Prove2me | solution 1 for BOLDSelect.Balance.pairwise_eventual_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:12:22.016015+00:00
-- url     : https://prove2.me/submissions/1e884eb6-7f19-4369-bbc4-32bed3945b2e

import Theorems.hex_63.hex_bc.Thm_BOLDSelect_Balance_pairwise_sampleMean_lower_bound
import Theorems.hex_d4.hex_7d.Thm_BOLDSelect_Balance_cramer_sampleMean_eventual_lower

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y) (l₁ l₂ : ℝ)
    (hl₁ : l₁ ∈ interior (integrableExpSet id (F x)))
    (hl₂ : l₂ ∈ interior (integrableExpSet id (F y))) (δ : ℝ) (hδ : 0 < δ)
    (hv : deriv (cgf id (F x)) l₁ + 2 * δ ≤ deriv (cgf id (F y)) l₂)
    (m₁ m₂ : ℕ → ℕ) (hm₁ : Tendsto m₁ atTop atTop) (hm₂ : Tendsto m₂ atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.exp (-(m₁ n * (l₁ * deriv (cgf id (F x)) l₁ - cgf id (F x) l₁ +
          |l₁| * δ + ε) + m₂ n * (l₂ * deriv (cgf id (F y)) l₂ - cgf id (F y) l₂ +
          |l₂| * δ + ε)))) ≤
        P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
          (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} := by
  have hFx : IsProbabilityMeasure (F x) := by
    rw [← hW.law x 0]; exact Measure.isProbabilityMeasure_map (hW.meas x 0).aemeasurable
  have hFy : IsProbabilityMeasure (F y) := by
    rw [← hW.law y 0]; exact Measure.isProbabilityMeasure_map (hW.meas y 0).aemeasurable
  have e1 := hm₁.eventually (cramer_sampleMean_eventual_lower (F x) l₁ hl₁ δ hδ ε hε)
  have e2 := hm₂.eventually (cramer_sampleMean_eventual_lower (F y) l₂ hl₂ δ hδ ε hε)
  filter_upwards [e1, e2] with n h1 h2
  refine le_trans ?_ (pairwise_sampleMean_lower_bound P F W hW x y hxy (m₁ n) (m₂ n) _ _ δ hv)
  rw [neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul' h1 h2


