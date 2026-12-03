-- Prove2me | solution 1 for MindUploadPermutation.fixed_cyclic_comparison_sharp_false_positive_count
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T04:58:30.299478+00:00
-- url     : https://prove2.me/submissions/1112a612-7611-4106-8df5-37714942f48d

import Mathlib.Data.Finset.Max

theorem solution
    (n : Nat) (hn : 0 < n) :
    let rejects : (Nat → Nat) → Finset Nat := fun score =>
      (Finset.range n).filter (fun i => score ((i + 1) % n) < score i)
    (∀ score, (rejects score).card ≤ n - 1) ∧
      ∃ score, (rejects score).card = n - 1 := by
  classical
  dsimp only
  constructor
  · intro score
    let t := (Finset.range n).filter (fun i => score ((i+1)%n) < score i)
    change t.card ≤ n - 1
    by_contra! h
    have hs : t ⊆ Finset.range n := Finset.filter_subset _ _
    have heq := Finset.eq_of_subset_of_card_le hs (by simpa using (show n ≤ t.card by omega))
    have drops (i : ℕ) (hi : i < n) : score ((i+1)%n) < score i := by
      have hh : i ∈ t := heq ▸ Finset.mem_range.mpr hi
      exact (Finset.mem_filter.mp hh).2
    have chain (i : ℕ) (hi : i < n) : score i ≤ score 0 := by
      induction i with
      | zero => rfl
      | succ k ih =>
        have hk := drops k (by omega)
        rw [Nat.mod_eq_of_lt hi] at hk
        exact hk.le.trans (ih (by omega))
    have last := drops (n-1) (by omega)
    rw [show n-1+1=n by omega, Nat.mod_self] at last
    exact (not_lt_of_ge (chain (n-1) (by omega))) last
  · refine ⟨fun i => n - i, ?_⟩
    have hf : (Finset.range n).filter (fun i => n - ((i+1)%n) < n-i) = Finset.range (n-1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      by_cases hi : i+1 < n
      · rw [Nat.mod_eq_of_lt hi]; omega
      · by_cases hlast : i+1 = n
        · rw [hlast, Nat.mod_self]; omega
        · omega
    rw [hf, Finset.card_range]
