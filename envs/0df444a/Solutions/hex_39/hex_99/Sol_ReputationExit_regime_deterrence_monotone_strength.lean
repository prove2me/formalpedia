-- Prove2me | solution 1 for ReputationExit.regime_deterrence_monotone_strength
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:17:29.098004+00:00
-- url     : https://prove2.me/submissions/59b2f7d8-d101-4a1b-802f-57596ad4dcff

import Theorems.hex_dc.hex_eb.Thm_ReputationExit_deterrence_iff_affordable_normal_normal
import Theorems.hex_e2.hex_d7.Thm_ReputationExit_regime_deterrence_normal_normal

set_option autoImplicit false



namespace ReputationExit.RDMAux

open ReputationExit MeasureTheory Set Filter Topology ProbabilityTheory NNReal

theorem main (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0) (w : ℝ≥0) (hw : w ≠ 0)
    (mu mu' : ℝ) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (hmu' : mu' ∈ Set.Ioo (0 : ℝ) 1) (hle : mu ≤ mu')
    (hdet : ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
      let G : RegimeGame :=
        ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
      ∀ c ∈ G.cstarZero, 1 / (1 + c) < mu) :
    ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
      let G' : RegimeGame :=
        ⟨cmax, hcmax, kappa, mu', gaussianPDFReal mu' τ.toNNReal, gaussianPDFReal 0 w⟩
      G'.cstarZero.Nonempty ∧ ∀ c ∈ G'.cstarZero, 1 / (1 + c) < mu' ∧ 0 < c := by
  obtain ⟨τ0, hτ0, H0⟩ := hdet
  obtain ⟨τ1, hτ1, H1⟩ := deterrence_iff_affordable_normal_normal cmax hcmax kappa mu hκ hκ' hmu w hw
  set τ : ℝ := min τ0 τ1 / 2 with hτ
  have hτpos : 0 < τ := by positivity
  have hτ0' : τ < τ0 := by
    have := min_le_left τ0 τ1; rw [hτ]; linarith
  have hτ1' : τ < τ1 := by
    have := min_le_right τ0 τ1; rw [hτ]; linarith
  obtain ⟨c1, hc1, hc1μ, hκ1⟩ := (H1 τ ⟨hτpos, hτ1'⟩).1 (H0 τ ⟨hτpos, hτ0'⟩)
  exact regime_deterrence_normal_normal cmax hcmax kappa mu' hκ hκ' hmu' w hw c1 hc1
    (lt_of_lt_of_le hc1μ hle) hκ1

end ReputationExit.RDMAux


open MeasureTheory Set Filter Topology ProbabilityTheory NNReal ReputationExit in
theorem solution (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0) (w : ℝ≥0) (hw : w ≠ 0)
    (mu mu' : ℝ) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (hmu' : mu' ∈ Set.Ioo (0 : ℝ) 1) (hle : mu ≤ mu')
    (hdet : ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
      let G : RegimeGame :=
        ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
      ∀ c ∈ G.cstarZero, 1 / (1 + c) < mu) :
    ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
      let G' : RegimeGame :=
        ⟨cmax, hcmax, kappa, mu', gaussianPDFReal mu' τ.toNNReal, gaussianPDFReal 0 w⟩
      G'.cstarZero.Nonempty ∧ ∀ c ∈ G'.cstarZero, 1 / (1 + c) < mu' ∧ 0 < c :=
  ReputationExit.RDMAux.main cmax hcmax kappa hκ hκ' w hw mu mu' hmu hmu' hle hdet
