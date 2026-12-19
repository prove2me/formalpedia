-- Prove2me | solution 1 for ReputationExit.theorem_2_markov_crossing_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:01:29.243402+00:00
-- url     : https://prove2.me/submissions/5cbd20df-c124-485a-b41a-07b3025aa342

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
import Theorems.hex_f5.hex_a1.Thm_ReputationExit_theorem_2_markov_crossing_lipschitz
import Theorems.hex_f3.hex_a7.Thm_ReputationExit_gaussian_prior_regular

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology ProbabilityTheory

/-- **Theorem 2, single-crossing step, for normal priors** (the normal–normal structure of
footnote 21): if each prior `P_τ` is the normal density `N(μ, τ)`, the conclusion of the
single-crossing step of Theorem 2 holds. -/
theorem theorem_2_markov_crossing_gaussian_main (cmax : ℝ) (hcmax : 0 < cmax)
    (kappa q : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ)
    (hP : ∀ τ > 0, P τ = gaussianPDFReal mu τ.toNNReal) :
    ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        (1 / (1 + cstar) < mu → ∃ xs : ℝ,
          (∀ y < xs, 0 < G.gain ς cstar (RegimeGame.cutoff y).1 y) ∧
          (∀ y, xs < y → G.gain ς cstar (RegimeGame.cutoff y).1 y < 0)) := by
  refine theorem_2_markov_crossing_lipschitz cmax hcmax kappa q mu cstar hκ hcstar P ?_
  intro τ hτ
  have hv : τ.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hτ).ne'
  obtain ⟨⟨Lp, hL⟩, hd⟩ := gaussian_prior_regular mu τ.toNNReal hv
  obtain ⟨b, hb⟩ := hd (1 / (1 + cstar))
  rw [hP τ hτ]
  exact ⟨Lp, b, hL, hb⟩

end ReputationExit

open ReputationExit MeasureTheory Set Filter Topology ProbabilityTheory in
theorem solution (cmax : ℝ) (hcmax : 0 < cmax)
    (kappa q : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ)
    (hP : ∀ τ > 0, P τ = gaussianPDFReal mu τ.toNNReal) :
    ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        (1 / (1 + cstar) < mu → ∃ xs : ℝ,
          (∀ y < xs, 0 < G.gain ς cstar (RegimeGame.cutoff y).1 y) ∧
          (∀ y, xs < y → G.gain ς cstar (RegimeGame.cutoff y).1 y < 0)) :=
  ReputationExit.theorem_2_markov_crossing_gaussian_main cmax hcmax kappa q mu cstar hκ hcstar P hP
