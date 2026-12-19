-- Prove2me | solution 1 for MixedPB.greedy_with_preselection_half_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:23:45.826787+00:00
-- url     : https://prove2.me/submissions/cd2ee699-4059-4fe0-96fe-4bb3e51d227b

import Theorems.hex_87.hex_6d.Thm_MixedPB_greedy_efficient_up_to_one_among_outcomes_containing_preselection

set_option autoImplicit false

open MixedPB

namespace GreedyHalfP0

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma welfare_eq (I : Instance n P) (S : Finset P) :
    welfare I S = ∑ q ∈ S, I.cost q * (supporters I q).card := by
  unfold welfare costSatisfaction costSet
  have : ∀ i, ∑ q ∈ S ∩ I.approvals i, I.cost q
      = ∑ q ∈ S, if i ∈ supporters I q then I.cost q else 0 := by
    intro i
    rw [← Finset.sum_filter]
    congr 1; ext q; simp [supporters, Finset.mem_inter]
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
    Finset.univ_inter]; ring

lemma welfare_nonneg (I : Instance n P) (S : Finset P) : 0 ≤ welfare I S := by
  rw [welfare_eq]
  exact Finset.sum_nonneg fun q _ => mul_nonneg (I.cost_pos q).le (Nat.cast_nonneg _)

lemma welfare_mono (I : Instance n P) (S T : Finset P) (h : S ⊆ T) :
    welfare I S ≤ welfare I T := by
  rw [welfare_eq, welfare_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg h
    (fun q _ _ => mul_nonneg (I.cost_pos q).le (Nat.cast_nonneg _))

lemma welfare_insert (I : Instance n P) (S : Finset P) (p : P) (hp : p ∉ S) :
    welfare I (insert p S) = welfare I S + welfare I {p} := by
  rw [welfare_eq, welfare_eq, welfare_eq, Finset.sum_insert hp, Finset.sum_singleton]
  ring

lemma run_mono (I : Instance n P) (B : ℝ) (v : GreedyVariant) (S T : Finset P)
    (h : GreedyRun I B v S T) : S ⊆ T := by
  induction h with
  | stop _ _ => exact le_rfl
  | stop_early _ _ _ _ _ => exact le_rfl
  | step_standard S T p _ _ _ ih => exact (Finset.subset_insert p S).trans ih
  | step_early S T p _ _ _ _ ih => exact (Finset.subset_insert p S).trans ih

end GreedyHalfP0

open GreedyHalfP0 in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (P₀ Q : Finset P)
    (hP₀ : costSet I P₀ ≤ B_G) (hcost : ∀ p, p ∉ P₀ → costSet I P₀ + I.cost p ≤ B_G)
    (hQ : IsGreedyOutcome I v B_G P₀ Q) :
    ∃ p, FeasibleAt I B_G (insert p P₀) ∧ ∀ S, P₀ ⊆ S → FeasibleAt I B_G S →
      welfare I S ≤ welfare I Q + welfare I {p} ∧
      welfare I S ≤ 2 * max (welfare I Q) (welfare I (insert p P₀)) := by
  have hP₀Q : P₀ ⊆ Q := run_mono I B_G v P₀ Q hQ
  have hfeas : ∀ p, FeasibleAt I B_G (insert p P₀) := by
    intro p
    by_cases hp : p ∈ P₀
    · rw [Finset.insert_eq_of_mem hp]; exact hP₀
    · unfold FeasibleAt costSet; rw [Finset.sum_insert hp, add_comm]; exact hcost p hp
  have key : ∃ p, ∀ S, P₀ ⊆ S → FeasibleAt I B_G S →
      welfare I S ≤ welfare I Q + welfare I {p} := by
    rcases greedy_efficient_up_to_one_among_outcomes_containing_preselection I v B_G P₀ Q hQ
      with h | ⟨p, hp, h⟩
    · obtain ⟨p⟩ := ‹Nonempty P›
      exact ⟨p, fun S h0 hS => le_add_of_le_of_nonneg (h S h0 hS) (welfare_nonneg I _)⟩
    · exact ⟨p, fun S h0 hS => by rw [← welfare_insert I Q p hp]; exact h S h0 hS⟩
  obtain ⟨p, hp⟩ := key
  refine ⟨p, hfeas p, fun S h0 hS => ⟨hp S h0 hS, ?_⟩⟩
  have h1 := hp S h0 hS
  have h2 : welfare I {p} ≤ welfare I (insert p P₀) :=
    welfare_mono I _ _ (by simp)
  have h3 := le_max_left (welfare I Q) (welfare I (insert p P₀))
  have h4 := le_max_right (welfare I Q) (welfare I (insert p P₀))
  linarith
