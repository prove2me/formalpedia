-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.interval_model_admissible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:52:29.047103+00:00
-- url     : https://prove2.me/submissions/bb666c6d-730c-41e2-a3ca-bfe85bb8e74b

import Mathlib

theorem solution {n : ℕ} (lo hi : Fin n → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (hle : ∀ j, lo j ≤ hi j) :
    let S : Set (Fin n → ℝ) := {p | (∀ j, lo j ≤ p j ∧ p j ≤ hi j) ∧ ∑ j, p j = 1}
    IsClosed S ∧ S ⊆ stdSimplex ℝ (Fin n) ∧
      (S.Nonempty ↔ (∑ j, lo j ≤ 1 ∧ 1 ≤ ∑ j, hi j)) := by
  intro S
  refine ⟨?_, ?_, ?_⟩
  · have h1 : IsClosed {p : Fin n → ℝ | ∀ j, lo j ≤ p j ∧ p j ≤ hi j} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j =>
        (isClosed_le continuous_const (continuous_apply j)).inter
          (isClosed_le (continuous_apply j) continuous_const)
    have h2 : IsClosed {p : Fin n → ℝ | ∑ j, p j = 1} :=
      isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const
    exact h1.inter h2
  · rintro p ⟨hb, hs⟩
    exact ⟨fun j => le_trans (hlo j) (hb j).1, hs⟩
  · constructor
    · rintro ⟨p, hb, hs⟩
      constructor
      · rw [← hs]; exact Finset.sum_le_sum fun j _ => (hb j).1
      · rw [← hs]; exact Finset.sum_le_sum fun j _ => (hb j).2
    · rintro ⟨h1, h2⟩
      set L := ∑ j, lo j
      set H := ∑ j, hi j
      by_cases hLH : L < H
      · set θ := (1 - L) / (H - L) with hθ
        have hpos : 0 < H - L := by linarith
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hpos.le
        have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr (by linarith)
        refine ⟨fun j => lo j + θ * (hi j - lo j), fun j => ⟨?_, ?_⟩, ?_⟩
        · have := mul_nonneg hθ0 (sub_nonneg.mpr (hle j)); simp only; linarith
        · have := mul_le_mul_of_nonneg_right hθ1 (sub_nonneg.mpr (hle j)); simp only; linarith
        · simp only
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
          change L + θ * (H - L) = 1
          rw [hθ, div_mul_cancel₀ _ hpos.ne']; ring
      · have hH : H ≤ L := le_of_not_gt hLH
        have hHL : L ≤ H := Finset.sum_le_sum fun j _ => hle j
        refine ⟨lo, fun j => ⟨le_refl _, hle j⟩, ?_⟩
        change L = 1; linarith
