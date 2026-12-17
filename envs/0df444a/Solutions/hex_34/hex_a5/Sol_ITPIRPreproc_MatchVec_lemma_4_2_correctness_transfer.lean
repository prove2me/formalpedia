-- Prove2me | solution 1 for ITPIRPreproc.MatchVec.lemma_4_2_correctness_transfer
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-11-30T03:44:00.734136+00:00
-- url     : https://prove2.me/submissions/8622dfbb-df58-46a9-b271-e9b3965bfa2b

import Mathlib
import Definitions.hex_d1.hex_6c.Def_ITPIRPreproc_MatchVec_CompilerRoundModels

open MeasureTheory
open scoped ENNReal

open ITPIRPreproc.MatchVec

theorem solution (S : Scheme) (n lam s : ℕ)
    (h : FailureModeled S n lam s) :
    PerRoundCorrect S n lam ((7 / 8 : ℝ≥0∞) ^ s) := by
  intro D A hA j
  obtain ⟨hmeas, hfac⟩ := h D A hA j
  set P : List (List Bool) → Set Tapes := fun qs => queryPrefix S n lam D A j qs with hP
  set F : Set Tapes := {ω | RoundFailure S n lam D A ω j} with hF
  -- the conditional failure probability is at most `(7/8)^s` on every prefix
  have hterm : ∀ qs, tapeLaw (P qs ∩ F) ≤ tapeLaw (P qs) * (7 / 8 : ℝ≥0∞) ^ s := by
    intro qs
    rcases eq_or_ne (tapeLaw (P qs)) 0 with h0 | h0
    · rw [h0, zero_mul]
      exact le_of_le_of_eq (measure_mono Set.inter_subset_left) h0
    · obtain ⟨M, hM⟩ := hfac qs (pos_iff_ne_zero.mpr h0)
      rw [hM]
      gcongr
      calc M.μ M.failure ≤ M.μ (Set.iInter fun ℓ => M.bad ℓ) := measure_mono M.failure_subset
        _ = ∏ ℓ, M.μ (M.bad ℓ) := M.bad_indep
        _ ≤ (7 / 8 : ℝ≥0∞) ^ (Finset.univ : Finset (Fin s)).card :=
            Finset.prod_le_pow_card _ _ _ fun ℓ _ => M.bad_le ℓ
        _ = (7 / 8 : ℝ≥0∞) ^ s := by rw [Finset.card_univ, Fintype.card_fin]
  -- the prefixes partition the sample space
  have hcover : F ⊆ ⋃ qs, P qs ∩ F := by
    intro ω hω
    exact Set.mem_iUnion.mpr ⟨(history S n lam D A ω j).map Round.query, rfl, hω⟩
  have hdisj : Pairwise (Function.onFun Disjoint P) := by
    intro qs qs' hne
    refine Set.disjoint_left.mpr fun ω h1 h2 => hne ?_
    exact h1.symm.trans h2
  have hsum : ∑' qs, tapeLaw (P qs) ≤ 1 := by
    have : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance
    rw [← measure_iUnion hdisj hmeas]
    exact prob_le_one
  calc tapeLaw F ≤ tapeLaw (⋃ qs, P qs ∩ F) := measure_mono hcover
    _ ≤ ∑' qs, tapeLaw (P qs ∩ F) := measure_iUnion_le _
    _ ≤ ∑' qs, tapeLaw (P qs) * (7 / 8 : ℝ≥0∞) ^ s := ENNReal.tsum_le_tsum hterm
    _ = (∑' qs, tapeLaw (P qs)) * (7 / 8 : ℝ≥0∞) ^ s := ENNReal.tsum_mul_right
    _ ≤ 1 * (7 / 8 : ℝ≥0∞) ^ s := by gcongr
    _ = (7 / 8 : ℝ≥0∞) ^ s := one_mul _
