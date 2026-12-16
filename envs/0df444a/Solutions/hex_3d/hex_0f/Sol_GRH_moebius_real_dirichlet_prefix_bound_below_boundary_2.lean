-- Prove2me | solution 2 for GRH.moebius_real_dirichlet_prefix_bound_below_boundary
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:20:58.735309+00:00
-- url     : https://prove2.me/submissions/0ecf4601-d8a7-476c-abb6-3ca4c2245708

import Theorems.hex_fe.hex_f3.Thm_moebius_dirichlet_partialSum_tendsto_of_half_lt

open scoped BigOperators

namespace MoebiusPrefixBoundDev

/-- The sum over `range n` equals the sum over `Icc 1 (n - 1)`: the `j = 0` term vanishes. -/
lemma range_eq_Icc (σ : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (ArithmeticFunction.moebius j : ℝ) * (j : ℝ) ^ (-σ) =
      ∑ j ∈ Finset.Icc 1 (n - 1), (ArithmeticFunction.moebius j : ℝ) * (j : ℝ) ^ (-σ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hr : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp)]
    simp

theorem prefix_bound (σ : ℝ) (hhalf : (1/2 : ℝ) < σ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |∑ j ∈ Finset.range n,
      (ArithmeticFunction.moebius j : ℝ) * (j : ℝ) ^ (-σ)| ≤ B := by
  obtain ⟨L, hL⟩ := moebius_dirichlet_partialSum_tendsto_of_half_lt σ hhalf
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hL).exists_norm_le
  refine ⟨max C 0, le_max_right _ _, fun n => ?_⟩
  rw [range_eq_Icc]
  exact le_trans (hC _ ⟨n - 1, rfl⟩) (le_max_left _ _)

end MoebiusPrefixBoundDev

theorem solution
    (σ : ℝ) (hhalf : (1/2 : ℝ) < σ) (hrecord : σ ≤ (0.8749570698 : ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |∑ j ∈ Finset.range n,
      (ArithmeticFunction.moebius j : ℝ) * (j : ℝ) ^ (-σ)| ≤ B :=
  MoebiusPrefixBoundDev.prefix_bound σ hhalf
