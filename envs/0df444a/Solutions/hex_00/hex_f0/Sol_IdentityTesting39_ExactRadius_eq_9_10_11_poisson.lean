-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.eq_9_10_11_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:39:35.236832+00:00
-- url     : https://prove2.me/submissions/2265dcd3-7437-4b96-b658-dda9e446ac1e

import Theorems.hex_7d.hex_87.Thm_IdentityTesting39_ExactRadius_poi_eq9_tv_bound
import Theorems.hex_32.hex_ef.Thm_IdentityTesting39_ExactRadius_poi_eq10_chi_square
import Theorems.hex_5b.hex_09.Thm_IdentityTesting39_ExactRadius_poi_eq11_hellinger_le_triangular
import Theorems.hex_b0.hex_f4.Thm_IdentityTesting39_ExactRadius_poi_mixture_probability

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open IdentityTesting39.ExactRadius

theorem solution :
    (∀ (μ : Measure ℝ) (n : ℝ), NonnegativeSecondMomentLaw μ → 0 ≤ n →
      IsProbabilityMeasure (scalarPoissonMixture n μ) ∧
      MarkovChainCLT.tvDist (scalarPoissonMixture n μ)
        (poissonMeasure (Real.toNNReal (n*scalarMean μ))) ≤ n^2*scalarVariance μ) ∧
    (∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
      ∀ (μ : Measure ℝ) (n R : ℝ), NonnegativeSecondMomentLaw μ →
        0 < n → 0 < scalarMean μ → 0 ≤ R →
        (∀ᵐ u ∂μ, |u-scalarMean μ| ≤ R) → n*R^2/scalarMean μ ≤ c →
        1 + chiSquare (scalarPoissonMixture n μ)
          (poissonMeasure (Real.toNNReal (n*scalarMean μ))) =
            ∫⁻ u, ∫⁻ u', ENNReal.ofReal (Real.exp
              (n*(u-scalarMean μ)*(u'-scalarMean μ)/scalarMean μ)) ∂μ ∂μ ∧
        chiSquare (scalarPoissonMixture n μ)
          (poissonMeasure (Real.toNNReal (n*scalarMean μ))) ≤
            ENNReal.ofReal (C*n^2*(scalarVariance μ)^2/(scalarMean μ)^2)) ∧
    (∀ (ι : Type) [Fintype ι] (r q : ι → ℝ), (∀ i, 0 ≤ r i) → (∀ i, 0 ≤ q i) →
      (∑ i, (Real.sqrt (r i)-Real.sqrt (q i))^2) ≤ ∑ i, triangularCost (q i) (r i)) ∧
    (∀ (ι : Type) [Fintype ι] (n : ℝ) (π : Measure (ι → ℝ)),
      IsProbabilityMeasure π → IsProbabilityMeasure (poissonMixture n π)) :=
  ⟨fun μ n hμ hn => poi_eq9_tv_bound μ n hμ hn, fun c hc => poi_eq10_chi_square c hc,
   fun ι _ r q hr hq => poi_eq11_hellinger_le_triangular ι r q hr hq,
   fun ι _ n π hπ => poi_mixture_probability ι n π hπ⟩
