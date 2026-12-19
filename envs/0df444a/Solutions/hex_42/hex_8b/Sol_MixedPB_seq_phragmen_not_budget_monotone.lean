-- Prove2me | solution 1 for MixedPB.seq_phragmen_not_budget_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:21:26.597167+00:00
-- url     : https://prove2.me/submissions/b40f0f96-3db4-42c5-a2ae-142bbecb9e2b

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen

set_option autoImplicit false

namespace MixedPB
namespace PhragNotMono

/-- Project 0 (cost 3) approved by all three voters; project 1 (cost 6/5) by voter 0. -/
noncomputable def inst : Instance 3 (Fin 2) where
  budget := 3
  approvals := ![{0, 1}, {0}, {0}]
  cost := ![3, 6 / 5]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp
  support_nonempty := by intro p; fin_cases p <;> decide

lemma sup0 : supporters inst 0 = Finset.univ := by simp only [supporters, inst]; decide
lemma sup1 : supporters inst 1 = {0} := by simp only [supporters, inst]; decide
lemma c0 : inst.cost 0 = 3 := rfl
lemma c1 : inst.cost 1 = 6 / 5 := rfl

lemma earned0 (t : ℝ) : phragmenEarned inst (fun _ => 0) 0 t = 3 * max 0 t := by
  unfold phragmenEarned; rw [sup0]; simp [Finset.sum_const]

lemma earned1 (t : ℝ) : phragmenEarned inst (fun _ => 0) 1 t = max 0 t := by
  unfold phragmenEarned; rw [sup1]; simp

lemma exh_small : ExhaustiveAt inst (6 / 5) {1} := by
  intro p hp
  fin_cases p
  · simp [costSet, c0, c1]
  · simp at hp

lemma run_small :
    SeqPhragmenRun inst (6 / 5) (fun _ => 0) ∅ (phragmenUpdate inst (fun _ => 0) 1 (6 / 5)) {1} := by
  refine SeqPhragmenRun.step _ ∅ _ {1} 1 (6 / 5) ⟨by simp, by simp [costSet, c1]⟩ ?_ ?_ ?_
  · rw [earned1, c1]; norm_num
  · intro q hq s hs
    fin_cases q
    · exfalso; have := hq.2; simp [costSet, c0] at this; norm_num at this
    · show phragmenEarned inst (fun _ => 0) 1 s < inst.cost 1
      rw [earned1, c1]
      rcases le_total 0 s with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; norm_num
  · simpa using (SeqPhragmenRun.stop _ {1} (Or.inl exh_small) :
      SeqPhragmenRun inst (6 / 5) (phragmenUpdate inst (fun _ => 0) 1 (6 / 5)) {1}
        (phragmenUpdate inst (fun _ => 0) 1 (6 / 5)) {1})

lemma not_aff_after0 (q : Fin 2) : ¬ AffordableAt inst 3 {0} q := by
  rintro ⟨hq, hc⟩
  fin_cases q
  · simp at hq
  · simp [costSet, c0, c1] at hc; norm_num at hc

lemma aff0 : AffordableAt inst 3 ∅ 0 := ⟨by simp, by simp [costSet, c0]⟩
lemma aff1 : AffordableAt inst 3 ∅ 1 := ⟨by simp, by simp [costSet, c1]; norm_num⟩

lemma from0 {ℓ ℓf : Fin 3 → ℝ} {U : Finset (Fin 2)}
    (h : SeqPhragmenRun inst 3 ℓ {0} ℓf U) : U = {0} := by
  cases h with
  | stop => rfl
  | step _ _ _ _ q _ haff => exact absurd haff (not_aff_after0 q)

lemma run_large {ℓf : Fin 3 → ℝ} {U : Finset (Fin 2)}
    (h : SeqPhragmenRun inst 3 (fun _ => 0) ∅ ℓf U) : U = {0} := by
  cases h with
  | stop _ _ hstop =>
    rcases hstop with hex | hnone
    · have := hex 1 (by simp); simp [costSet, c1] at this; norm_num at this
    · have := hnone 1 aff1; rw [sup1] at this; simp at this
  | step _ _ _ _ p t haff ht hmin hrest =>
    have hp : p = 0 := by
      by_contra hne
      have hp1 : p = 1 := by fin_cases p <;> simp_all
      subst hp1
      rw [earned1, c1] at ht
      have htv : t = 6 / 5 := by
        rcases le_total 0 t with h | h
        · rw [max_eq_right h] at ht; linarith
        · rw [max_eq_left h] at ht; linarith
      have := hmin 0 aff0 1 (by rw [htv]; norm_num)
      rw [earned0, c0] at this; norm_num at this
    subst hp
    exact from0 (by simpa using hrest)

end PhragNotMono
end MixedPB

open MixedPB MixedPB.PhragNotMono in
theorem solution : ∃ (n : ℕ) (I : Instance n (Fin 2)) (B₁ B₂ : ℝ) (T : Finset (Fin 2)),
    B₁ ≤ B₂ ∧ IsSeqPhragmenOutcome I B₁ (fun _ => 0) ∅ T ∧
      ∀ U, IsSeqPhragmenOutcome I B₂ (fun _ => 0) ∅ U → ¬ T ⊆ U := by
  refine ⟨3, inst, 6 / 5, 3, {1}, by norm_num, ⟨_, run_small⟩, ?_⟩
  rintro U ⟨ℓf, h⟩
  rw [run_large h]; decide
