-- Prove2me | solution 1 for BOLDSelect.Balance.bold_learns_optimality_conditions_exponential
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T03:59:51.379405+00:00
-- url     : https://prove2.me/submissions/38b58d42-9031-40b1-b723-85644c6b93db

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_73.hex_5b.Thm_BOLDSelect_Balance_assumptions_exponential
import Theorems.hex_91.hex_fc.Thm_BOLDSelect_Balance_bold_learns_optimality_conditions_of_curvature

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then expMeasure θ⁻¹ else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n => balanceSum Fam
        (sampleCount (fun m => X m ω) n)
        (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar) atTop (𝓝 1) ∧
      ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
        Tendsto (fun n =>
        gammaRate Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar y /
        gammaRate Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar z) atTop (𝓝 1) := by
  set a : Fin M → ℝ := fun x => μ x / 2 with ha
  set b : Fin M → ℝ := fun x => μ x + 1 with hb
  have hapos : ∀ x, 0 < a x := fun x => by simp only [ha]; linarith [hμpos x]
  have hH : ∀ x, a x < b x ∧ μ x ∈ Ioo (a x) (b x) := fun x => by
    have := hμpos x
    simp only [ha, hb]
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨hP, hΘ, hA1, hA2, hA3, hC⟩ := assumptions_exponential Fam hFam μ a b hapos hH
  exact bold_learns_optimality_conditions_of_curvature hM P Fam hP μ hμ xstar hxstar a b hH
    (fun _ => Ioi 0) hΘ hA1 hA2 hA3 hC W hW θ0 (fun x => hθ0 x) X hX


