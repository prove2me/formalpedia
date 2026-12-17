-- Prove2me | solution 1 for DownstreamSwap.partition_loss
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:18:08.542592+00:00
-- url     : https://prove2.me/submissions/64b1060c-67ba-4e9e-9ef8-b607a6640a28

import Definitions.hex_d5.hex_16.Def_DownstreamSwap_Partitions
open DownstreamSwap Finset

theorem solution {d k T : ℕ} [NeZero d] {P : Finset (Fin d → ℝ)}
    (π : Fin T → (Fin d → ℝ) × (Fin d → ℝ)) (hp : ∀ t, (π t).1 ∈ P)
    (ρ : P → Fin k) (B : ℝ) :
    totalBias π ρ ≤ B ↔
      ∀ (I : Fin k → Fin d) (s : Fin k → Bool),
        (∑ t, let a := ρ ⟨(π t).1, hp t⟩
              (if s a then (1:ℝ) else -1) * ((π t).2 (I a) - (π t).1 (I a))) ≤ B := by
  classical
  let r (t : Fin T) := ρ ⟨(π t).1, hp t⟩
  let v (a : Fin k) := ∑ t ∈ univ.filter (fun t => r t = a), ((π t).2 - (π t).1)
  have he : totalBias π ρ = ∑ a, ‖v a‖ := by
    apply sum_congr rfl
    intro a _
    rw [← norm_neg (v a)]
    unfold bias v
    rw [← sum_neg_distrib, sum_filter]
    congr 1
    apply sum_congr rfl
    intro t _
    simp only [Set.mem_setOf_eq, (hp t), exists_prop_of_true, neg_sub, r]
  have hs (I : Fin k → Fin d) (s : Fin k → Bool) :
      (∑ t, (if s (r t) then (1:ℝ) else -1) * ((π t).2 (I (r t)) - (π t).1 (I (r t)))) =
      ∑ a, (if s a then (1:ℝ) else -1) * v a (I a) := by
    rw [← univ.sum_fiberwise r]
    apply sum_congr rfl
    intro a _
    simp only [v, Finset.sum_apply, Pi.sub_apply, mul_sum]
    exact sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
  rw [he]
  constructor
  · intro h I s
    refine (hs I s).le.trans ((sum_le_sum ?_).trans h)
    intro a _
    have hcoord := norm_le_pi_norm (v a) (I a)
    rw [Real.norm_eq_abs] at hcoord
    split <;> simp only [one_mul, neg_one_mul] <;> exact le_trans (by first | apply le_abs_self | apply neg_le_abs) hcoord
  · intro h
    have witness (a : Fin k) : ∃ i : Fin d, ‖v a‖ = |v a i| := by
      obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => |v a i|) univ_nonempty
      refine ⟨i, le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => ?_) ?_⟩
      · exact hi j (mem_univ _)
      · simpa only [Real.norm_eq_abs] using norm_le_pi_norm (v a) i
    choose I hI using witness
    let s (a : Fin k) := decide (0 ≤ v a (I a))
    apply le_trans _ ((hs I s).ge.trans (h I s))
    apply sum_le_sum
    intro a _
    rw [hI a]
    by_cases hp : 0 ≤ v a (I a)
    · simp [s, hp, abs_of_nonneg]
    · simp [s, hp, abs_of_neg (lt_of_not_ge hp)]
