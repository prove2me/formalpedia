-- Prove2me | solution 1 for PersuadeLearn.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:41:25.556105+00:00
-- url     : https://prove2.me/submissions/5f196023-abb4-44db-90c7-8cafae6896e9

import Mathlib
import Theorems.hex_a3.hex_b6.Thm_PersuadeLearn_rule_to_seq
import Theorems.hex_49.hex_fb.Thm_PersuadeLearn_interval_seq_to_rule
import Theorems.hex_15.hex_b8.Thm_PersuadeLearn_interval_dominates
import Theorems.hex_bf.hex_df.Thm_PersuadeLearn_proposition_2

open MeasureTheory ProbabilityTheory

open PersuadeLearn in
theorem solution (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (μ₁ : Measure Belief)
    [IsProbabilityMeasure μ₁] (hπ : firstMoment μ₁ < l) (σ : ℕ → Kernel Belief Belief)
    [∀ t, IsMarkovKernel (σ t)] (T : ℕ∞) (hσ : IsMartingaleKernels T σ)
    (hBOP : IsBlackwellPreservingMartingale μ₁ σ T) (w : ℕ → ℝ) (hw : IsAdmissibleWeights T w) :
    ∃ τ, IsIntervalRule l μ₁ σ T τ ∧ IsOptimalRule l μ₁ σ T w τ := by
  obtain ⟨μ, ν, hfeas, hint, hbest⟩ := proposition_2 l hl0 hl1 μ₁ σ T hσ w hw
  obtain ⟨τ, hτI, hτF, hτlaw⟩ := interval_seq_to_rule l μ₁ σ T μ ν hfeas hint
  have hval : ruleValue μ₁ σ T w τ = seqValue T w ν := by
    unfold ruleValue seqValue
    congr 1
    funext t
    split_ifs with ht
    · rw [(hτlaw t ht).2]
    · rfl
  refine ⟨τ, hτI, hτF, fun τ' hτ' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := rule_to_seq μ₁ σ T τ' hτ'.1
  have hseq : IsFeasibleSeq l μ₁ σ T (contLaw μ₁ σ τ') (stopLaw μ₁ σ τ') :=
    ⟨h1, fun t ht => ⟨h2 t ht, hτ'.2 t ht⟩, h3⟩
  obtain ⟨μ'', ν'', hf'', hi'', hm''⟩ :=
    interval_dominates l hl0 hl1 μ₁ hπ σ T hσ hBOP _ _ hseq
  have : ruleValue μ₁ σ T w τ' = seqValue T w ν'' := by
    unfold ruleValue seqValue
    congr 1
    funext t
    split_ifs with ht
    · rw [hm'' t ht]
    · rfl
  rw [this, hval]
  exact hbest μ'' ν'' hf'' hi''
