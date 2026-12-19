-- Prove2me | solution 1 for primeGaps168_gap_of_two_hits
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:51:03.0102+00:00
-- url     : https://prove2.me/submissions/4c3b19f3-1426-417a-8fba-a4472d43e147

import Mathlib
open Filter

/- The final implication in Li's 37-shift argument. The two detected primes
   need not themselves be consecutive. -/
theorem solution (h : ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧
      ∃ a ∈ ({0,6,10,12,16,22,28,30,36,40,48,52,58,66,70,72,78,82,90,96,
        100,106,112,118,120,126,132,136,138,142,148,150,156,160,162,166,168} : Finset ℕ),
      ∃ b ∈ ({0,6,10,12,16,22,28,30,36,40,48,52,58,66,70,72,78,82,90,96,
        100,106,112,118,120,126,132,136,138,142,148,150,156,160,162,166,168} : Finset ℕ),
      a < b ∧ Nat.Prime (n + a) ∧ Nat.Prime (n + b)) :
    liminf (fun n : ℕ =>
      (Nat.nth Nat.Prime (n + 1) : EReal) -
      (Nat.nth Nat.Prime n : EReal)) atTop ≤ 168 := by
  apply liminf_le_of_frequently_le'
  rw [frequently_atTop]
  intro N
  obtain ⟨n, hn, a, _, b, hb, hab, hp, hq⟩ := h (Nat.nth Nat.Prime N)
  have bound : b ≤ 168 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    omega
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have next : Nat.nth Nat.Prime (Nat.count Nat.Prime (n+a) + 1) ≤ n+b := by
    have hc := Nat.count_strict_mono hp (Nat.add_lt_add_left hab n)
    exact (inc.monotone hc).trans_eq (Nat.nth_count hq)
  refine ⟨Nat.count Nat.Prime (n+a), inc.le_iff_le.mp ?_, ?_⟩
  · rw [Nat.nth_count hp]
    exact hn.trans (Nat.le_add_right n a)
  · rw [Nat.nth_count hp]
    apply EReal.sub_le_of_le_add'
    have hgap : Nat.nth Nat.Prime (Nat.count Nat.Prime (n+a) + 1) ≤ n+a+168 := by omega
    exact_mod_cast hgap
