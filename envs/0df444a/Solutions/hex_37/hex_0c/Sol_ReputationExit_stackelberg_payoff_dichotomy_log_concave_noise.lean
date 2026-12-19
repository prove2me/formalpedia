-- Prove2me | solution 1 for ReputationExit.stackelberg_payoff_dichotomy_log_concave_noise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:47:50.978742+00:00
-- url     : https://prove2.me/submissions/2a4630eb-5d96-47fa-9fea-9fd02506e140

import Theorems.hex_80.hex_66.Thm_ReputationExit_stackelberg_payoff_dichotomy
import Theorems.hex_5e.hex_f7.Thm_ReputationExit_assumption_3_log_concave_noise

set_option autoImplicit false

open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (q q' : ℝ → ℝ) (Q Q' : ℝ) (hqc : Continuous q) (hqpos : ∀ e, 0 < q e)
    (hqle : ∀ e, q e ≤ Q) (hqi : Integrable q) (hq1 : ∫ e, q e = 1) (hqs : ∀ e, q (-e) = q e)
    (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'c : Continuous q') (hq'le : ∀ e, |q' e| ≤ Q')
    (hmlr : ∀ u1 u2 d : ℝ, u1 ≤ u2 → 0 ≤ d → q (u2 + d) * q u1 ≤ q (u1 + d) * q u2)
    (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (P : ℝ → ℝ → ℝ)
    (hprior : ∀ τ > 0, Differentiable ℝ (P τ) ∧ (∀ θ, 0 < P τ θ) ∧ BddAbove (Set.range (P τ)) ∧
      Integrable (P τ) ∧ ∫ θ, P τ θ = 1 ∧ (∀ x, P τ (mu + x) = P τ (mu - x)) ∧
      Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) ∧ ∫ θ, (θ - mu) ^ 2 * P τ θ = τ) :
    ((∃ c1 ∈ Set.Icc 0 cmax, 1 / (1 + c1) < mu ∧ kappa c1 < 1) →
      ∀ M : ℝ, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, M < (G.fullEnv ς).lowerStackelberg 1) ∧
    ((∀ c ∈ Set.Icc 0 cmax, 1 / (1 + c) ≤ mu → 1 ≤ kappa c) →
      ∀ ε > 0, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, (G.fullEnv ς).lowerStackelberg 1 < ε) := by
  apply stackelberg_payoff_dichotomy cmax hcmax kappa q mu hκ P
  intro τ hτ
  obtain ⟨hd, hpos, hbdd, hi, hone, hsymm, hvi, hv⟩ := hprior τ hτ
  refine ⟨⟨1, one_pos, fun ς hς => ?_⟩, hvi, hv⟩
  exact (assumption_3_log_concave_noise q q' Q Q' hqc hqpos hqle hqi hq1 hqs hqd hq'c hq'le hmlr
    cmax hcmax kappa (P τ) mu ς hς.1).2 ⟨hd, hpos, hbdd, hi, hone, hsymm, hmu⟩

