-- Prove2me | solution 1 for OAI.DefocusingNLS.gaussian_not_almost_sure_global
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T22:35:36.192591+00:00
-- url     : https://prove2.me/submissions/805c9092-2759-46c0-b608-7376b39b9f57
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_0a.hex_fb.Thm_OAI_DefocusingNLS_gaussian_blowup

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate ContDiff

attribute [local instance 2000] instPolynormableSpace
  TopologicalSpace.PseudoMetrizableSpace.regularSpace

open OAI.DefocusingNLS

attribute [local irreducible] HasFiniteTimeSelfSimilarBlowup IsClassicalDefocusingFlow
  maximalSobolevInteractionDomain

theorem solution (p₀ : ℕ) :
    ∃ p k : ℕ, p₀ ≤ p ∧ Odd p ∧ 3 ≤ p ∧ ∃ hk : 8 < (k : ℝ),
      ∀ α : ℝ, (k : ℝ) + 6 < α →
        ¬ ∀ᵐ f ∂weightedGaussianLaw k α,
          maximalSobolevInteractionDomain k (by linarith) ((p - 1) / 2) f = univ := by
  obtain ⟨p, k, hp, hodd, hp3, hk, U, _, _, hU, hGauss⟩ := OAI.DefocusingNLS.gaussian_blowup p₀
  refine ⟨p, k, hp, hodd, hp3, hk, ?_⟩
  intro α hα hglobal
  have hnot : ∀ᵐ f ∂weightedGaussianLaw k α, f ∉ U := by
    filter_upwards [hglobal] with f hf
    intro hfU
    have hblow := (hU f hfU).2
    unfold HasFiniteTimeSelfSimilarBlowup at hblow
    obtain ⟨T, _, x, c, _, _, hb, _⟩ := hblow
    rw [hf] at hb
    exact not_bddAbove_univ hb
  have hzero : weightedGaussianLaw k α U = 0 := by
    rw [ae_iff] at hnot
    simpa only [not_not, Set.setOf_mem_eq] using hnot
  exact (hGauss α hα).2.2.ne' hzero
