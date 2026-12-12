-- Prove2me | solution 1 for BNSNoisyChannel.limits_exist
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:21:32.008882+00:00
-- url     : https://prove2.me/submissions/ebd10c14-bcf7-4f03-a0b6-adef7313a5e1

import Mathlib

open Filter Topology

theorem solution (c : ℕ → ℝ) (k : ℝ) (hk : 0 ≤ k) (hnn : ∀ n, 1 ≤ n → 0 ≤ c n)
    (hle : ∀ n, 1 ≤ n → c n ≤ k * n)
    (hsup : ∀ m n, 1 ≤ m → 1 ≤ n → c m + c n ≤ c (m + n)) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => c n / n) atTop (𝓝 L) := by
  let u : ℕ → ℝ := fun n => if n = 0 then 0 else -c n
  have hu : Subadditive u := by
    intro m n
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [u]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [u]
    have := hsup m n hm hn
    simp only [u, if_neg (by omega : m + n ≠ 0), if_neg (by omega : m ≠ 0), if_neg (by omega : n ≠ 0)]
    linarith
  have hb : BddBelow (Set.range fun n => u n / n) := by
    refine ⟨-k, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [u]; exact hk
    · have hn' : (0:ℝ) < n := by exact_mod_cast hn
      simp only [u, if_neg (by omega : n ≠ 0)]
      rw [le_div_iff₀ hn']
      have := hle n hn
      linarith
  have h := hu.tendsto_lim hb
  refine ⟨-hu.lim, ?_⟩
  have h2 := h.neg
  refine h2.congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp only [u, if_neg (by omega : n ≠ 0)]
    rw [neg_div, neg_neg]
