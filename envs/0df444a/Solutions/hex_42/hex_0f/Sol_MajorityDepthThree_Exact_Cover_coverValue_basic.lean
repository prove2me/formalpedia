-- Prove2me | solution 1 for MajorityDepthThree.Exact.Cover.coverValue_basic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:17:40.413994+00:00
-- url     : https://prove2.me/submissions/9ee6a398-1e39-450b-be73-4022a64c65d3

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.ENGAAux

theorem enga_p_pos' : 0 < p := by unfold p; positivity
theorem enga_q_pos' : 0 < q := by unfold q; have := enga_p_pos'; positivity
theorem enga_r_pos' : 0 < r := by unfold r; have := enga_p_pos'; positivity

theorem enga_one_feasible {α : Type} [DecidableEq α] (A : Family α) :
    CoverFeasible A q (fun _ => 1) := by
  refine ⟨fun _ _ => zero_le_one, ?_⟩
  intro S hS
  unfold contribution
  have hq := enga_q_pos'
  have hmem : S ∈ A.filter (fun U => U ⊆ S) := Finset.mem_filter.mpr ⟨hS, subset_refl S⟩
  have := Finset.single_le_sum (f := fun U => (1 : ℝ) * q ^ (S.card - U.card))
    (fun U _ => by positivity) hmem
  simp only [Nat.sub_self, pow_zero, mul_one] at this
  convert this using 2

theorem enga_cost_nonneg {α : Type} [DecidableEq α] (A : Family α) (f : Weight α)
    (hf : CoverFeasible A q f) : 0 ≤ cost A r f := by
  unfold cost
  have := enga_r_pos'
  exact Finset.sum_nonneg (fun U hU => mul_nonneg (hf.1 U hU) (by positivity))

end MajorityDepthThree.Exact.ENGAAux

open MajorityDepthThree.Exact MajorityDepthThree.Exact.ENGAAux

theorem solution {α : Type} [DecidableEq α] (A : Family α) :
    0 ≤ coverValue A r q ∧
    (∀ f : Weight α, CoverFeasible A q f → coverValue A r q ≤ cost A r f) ∧
    coverValue A r q ≤ ∑ U ∈ A, r ^ U.card := by
  have hne : ({v : ℝ | ∃ f : Weight α, CoverFeasible A q f ∧ cost A r f = v}).Nonempty :=
    ⟨_, fun _ => 1, enga_one_feasible A, rfl⟩
  have hbdd : BddBelow {v : ℝ | ∃ f : Weight α, CoverFeasible A q f ∧ cost A r f = v} := by
    refine ⟨0, ?_⟩
    rintro v ⟨f, hf, rfl⟩
    exact enga_cost_nonneg A f hf
  have h2 : ∀ f : Weight α, CoverFeasible A q f → coverValue A r q ≤ cost A r f := by
    intro f hf
    exact csInf_le hbdd ⟨f, hf, rfl⟩
  refine ⟨?_, h2, ?_⟩
  · apply le_csInf hne
    rintro v ⟨f, hf, rfl⟩
    exact enga_cost_nonneg A f hf
  · have := h2 (fun _ => 1) (enga_one_feasible A)
    unfold cost at this
    simpa using this
