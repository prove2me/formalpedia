-- Prove2me | solution 1 for MixedPB.equal_cost_greedy_optimal_among_outcomes_containing_preselection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:04:57.9017+00:00
-- url     : https://prove2.me/submissions/aee94775-fffe-4ef9-8aad-6925e49ad53b

import Theorems.hex_97.hex_09.Thm_MixedPB_greedy_rules_invariant_under_change_of_currency
import Theorems.hex_bc.hex_f0.Thm_MixedPB_unit_cost_greedy_optimal_among_outcomes_containing_preselection

set_option autoImplicit false

open MixedPB

namespace EqCostGreedy

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- The same instance with every cost normalized to `1`. -/
noncomputable def unitInst (I : Instance n P) (c : ℝ) (hc : 0 < c) : Instance n P where
  budget := I.budget / c
  approvals := I.approvals
  cost := fun _ => 1
  n_pos := I.n_pos
  budget_pos := div_pos I.budget_pos hc
  cost_pos := fun _ => one_pos
  support_nonempty := I.support_nonempty

lemma welfare_scale (I : Instance n P) (c : ℝ) (hc : 0 < c) (hcost : ∀ p, I.cost p = c)
    (S : Finset P) : welfare I S = c * welfare (unitInst I c hc) S := by
  unfold welfare costSatisfaction costSet
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [unitInst, hcost]

end EqCostGreedy

open EqCostGreedy in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (c : ℝ) (hcost : ∀ p, I.cost p = c) (v : GreedyVariant) (B_G : ℝ)
    (P₀ Q : Finset P) (hQ : IsGreedyOutcome I v B_G P₀ Q) :
    ∀ S, P₀ ⊆ S → FeasibleAt I B_G S → welfare I S ≤ welfare I Q := by
  intro S hS hSf
  by_cases hP : Nonempty P
  · obtain ⟨p0⟩ := hP
    have hc : 0 < c := hcost p0 ▸ I.cost_pos p0
    set U := unitInst I c hc
    have hscale : ∀ p, I.cost p = c * U.cost p := by intro p; simp [U, unitInst, hcost]
    have hB : c * (B_G / c) = B_G := by field_simp
    have hQ' : IsGreedyOutcome U v (B_G / c) P₀ Q := by
      have := ((greedy_rules_invariant_under_change_of_currency U I c hc rfl hscale
        (B_G / c) P₀ Q).1 v).1
      rw [hB] at this
      exact this hQ
    have hSf' : FeasibleAt U (B_G / c) S := by
      unfold FeasibleAt at hSf ⊢
      have : costSet I S = c * costSet U S := by
        unfold costSet; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => hscale p
      rw [le_div_iff₀ hc]
      linarith
    have := unit_cost_greedy_optimal_among_outcomes_containing_preselection U (fun _ => rfl) v
      (B_G / c) P₀ Q hQ' S hS hSf'
    rw [welfare_scale I c hc hcost, welfare_scale I c hc hcost]
    exact mul_le_mul_of_nonneg_left this hc.le
  · have hS0 : S = Q := by
      have : ∀ T : Finset P, T = ∅ := fun T => Finset.eq_empty_of_forall_notMem
        (fun x _ => hP ⟨x⟩)
      rw [this S, this Q]
    rw [hS0]
