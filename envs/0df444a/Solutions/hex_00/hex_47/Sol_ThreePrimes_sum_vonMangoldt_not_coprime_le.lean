-- Prove2me | solution 1 for ThreePrimes.sum_vonMangoldt_not_coprime_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:23:06.999017+00:00
-- url     : https://prove2.me/submissions/3837bd4c-8ba1-4948-b775-80a8d2d8c065

import Mathlib
import Definitions.hex_15.hex_b0.Def_TP_ThreePrimes_MajorArcs
import Theorems.hex_5c.hex_d4.Thm_ElliottHalberstam_sum_vonMangoldt_not_coprime_le
import Theorems.hex_7a.hex_42.Thm_ThreePrimes_sum_vonMangoldt_dvd_le

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius
open ThreePrimes
theorem solution {q : ℕ} (hq : 0 < q) (N : ℕ) :
    ∑ n ∈ (Ioc 0 N).filter (fun n ↦ ¬ Nat.Coprime n q), Λ n ≤ q * Real.log N := by
  have hpt : ∀ n ∈ (Ioc 0 N).filter (fun n ↦ ¬ Nat.Coprime n q),
      Λ n ≤ ∑ p ∈ q.primeFactors, if p ∣ n then Λ n else 0 := by
    intro n hn
    simp only [mem_filter] at hn
    by_cases hΛ : Λ n = 0
    · rw [hΛ]; exact sum_nonneg fun _ _ ↦ by split_ifs <;> simp
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 (vonMangoldt_ne_zero_iff.1 hΛ)
    have hpq : p ∣ q := by
      by_contra h
      exact hn.2 (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 h))
    have hmem : p ∈ q.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpq, hq.ne'⟩
    rw [← sum_erase_add _ _ hmem, if_pos (dvd_pow_self p (by omega))]
    have : 0 ≤ ∑ x ∈ q.primeFactors.erase p, if x ∣ p ^ k then Λ (p ^ k) else 0 :=
      sum_nonneg fun _ _ ↦ by split_ifs <;> simp [vonMangoldt_nonneg]
    linarith
  calc ∑ n ∈ (Ioc 0 N).filter (fun n ↦ ¬ Nat.Coprime n q), Λ n
      ≤ ∑ n ∈ (Ioc 0 N).filter (fun n ↦ ¬ Nat.Coprime n q),
          ∑ p ∈ q.primeFactors, if p ∣ n then Λ n else 0 := sum_le_sum hpt
    _ ≤ ∑ n ∈ Ioc 0 N, ∑ p ∈ q.primeFactors, if p ∣ n then Λ n else 0 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦
          sum_nonneg fun _ _ ↦ by split_ifs <;> simp [vonMangoldt_nonneg]
    _ = ∑ p ∈ q.primeFactors, ∑ n ∈ (Ioc 0 N).filter (fun n ↦ p ∣ n), Λ n := by
        rw [sum_comm]
        exact sum_congr rfl fun p _ ↦ (sum_filter _ _).symm
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log N :=
        sum_le_sum fun p hp ↦ sum_vonMangoldt_dvd_le (Nat.prime_of_mem_primeFactors hp) N
    _ = q.primeFactors.card * Real.log N := by rw [sum_const, nsmul_eq_mul]
    _ ≤ q * Real.log N := by
        apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg N)
        have : q.primeFactors.card ≤ q :=
          (card_le_card (fun p hp ↦ Nat.mem_divisors.2 ⟨Nat.dvd_of_mem_primeFactors hp, hq.ne'⟩)).trans
            (Nat.card_divisors_le_self q)
        exact_mod_cast this
