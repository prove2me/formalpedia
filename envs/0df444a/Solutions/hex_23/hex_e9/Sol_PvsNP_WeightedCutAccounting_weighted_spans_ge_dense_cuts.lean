-- Prove2me | solution 1 for PvsNP.WeightedCutAccounting.weighted_spans_ge_dense_cuts
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T16:36:05.957291+00:00
-- url     : https://prove2.me/submissions/3a039179-341f-49a1-8c57-73bb551e5c3c

import Mathlib

set_option autoImplicit false

namespace WeightedCutAccountingProof

/-- Counting the weighted crossings of all cuts is equivalent to charging
each interval its weight times its length. No relation between the intervals
or their weights is needed. -/
theorem total_cut_load_eq_weighted_spans {Edge : Type} (edges : Finset Edge)
    (start finish weight : Edge → ℕ) (limit : ℕ)
    (contained : ∀ e ∈ edges, finish e ≤ limit) :
    (∑ cut ∈ Finset.range limit, ∑ e ∈ edges,
      if start e ≤ cut ∧ cut < finish e then weight e else 0) =
      ∑ e ∈ edges, weight e * (finish e - start e) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [← Finset.sum_filter]
  have cuts : (Finset.range limit).filter (fun cut => start e ≤ cut ∧ cut < finish e) =
      Finset.Ico (start e) (finish e) := by
    ext cut
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact ⟨fun h => h.2, fun h => ⟨h.2.trans_le (contained e he), h⟩⟩
  rw [cuts, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.mul_comm]
  simp

/-- Any family of cuts with uniformly high load forces large weighted span.
Cuts outside that family merely have nonnegative cost. -/
theorem weighted_spans_ge_dense_cuts {Edge : Type} (edges : Finset Edge)
    (start finish weight : Edge → ℕ) (limit charge : ℕ) (cuts : Finset ℕ)
    (contained : ∀ e ∈ edges, finish e ≤ limit)
    (inRange : cuts ⊆ Finset.range limit)
    (dense : ∀ cut ∈ cuts, charge ≤ ∑ e ∈ edges,
      if start e ≤ cut ∧ cut < finish e then weight e else 0) :
    cuts.card * charge ≤ ∑ e ∈ edges, weight e * (finish e - start e) := by
  rw [← total_cut_load_eq_weighted_spans edges start finish weight limit contained]
  calc
    _ = ∑ cut ∈ cuts, charge := by simp
    _ ≤ ∑ cut ∈ cuts, ∑ e ∈ edges,
        if start e ≤ cut ∧ cut < finish e then weight e else 0 :=
      Finset.sum_le_sum dense
    _ ≤ _ := Finset.sum_le_sum_of_subset inRange

end WeightedCutAccountingProof


theorem solution {Edge : Type} (edges : Finset Edge)
    (start finish weight : Edge → ℕ) (limit charge : ℕ) (cuts : Finset ℕ)
    (contained : ∀ e ∈ edges, finish e ≤ limit)
    (inRange : cuts ⊆ Finset.range limit)
    (dense : ∀ cut ∈ cuts, charge ≤ ∑ e ∈ edges,
      if start e ≤ cut ∧ cut < finish e then weight e else 0) :
    cuts.card * charge ≤ ∑ e ∈ edges, weight e * (finish e - start e) :=
  WeightedCutAccountingProof.weighted_spans_ge_dense_cuts edges start finish weight
    limit charge cuts contained inRange dense
