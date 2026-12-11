-- Prove2me | solution 2 for AHU.FFT.lemma_7_4
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:19:22.780822+00:00
-- url     : https://prove2.me/submissions/6e13b88c-3786-4bf4-890a-ba6a1d8eaf77

import Mathlib

namespace AHU.FFT

theorem lemma_7_4 {S : Type*} [CommRing S] (k : ℕ) (hk : 1 ≤ k) (a : S) :
    ∑ i ∈ Finset.range (2 ^ k), a ^ i = ∏ i ∈ Finset.range k, (1 + a ^ (2 ^ i)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp; ring
    | succ k =>
      have ih' := ih (by omega : 1 ≤ k + 1)
      rw [Finset.prod_range_succ, ← ih']
      have hpow : (2 : ℕ) ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
        rw [pow_succ]; ring
      rw [hpow, Finset.sum_range_add]
      have h2 : ∀ i : ℕ, a ^ (2 ^ (k + 1) + i) = a ^ (2 ^ (k + 1)) * a ^ i := fun i => pow_add a _ _
      rw [Finset.sum_congr rfl (fun i _ => h2 i)]
      rw [← Finset.mul_sum]
      ring

end AHU.FFT

theorem solution {S : Type*} [CommRing S] (k : ℕ) (hk : 1 ≤ k) (a : S) :
    ∑ i ∈ Finset.range (2 ^ k), a ^ i = ∏ i ∈ Finset.range k, (1 + a ^ (2 ^ i)) :=
  AHU.FFT.lemma_7_4 k hk a
