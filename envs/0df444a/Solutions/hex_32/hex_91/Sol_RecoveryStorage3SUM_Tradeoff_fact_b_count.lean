-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.fact_b_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:06:35.864984+00:00
-- url     : https://prove2.me/submissions/0082e90e-1d2d-40d9-9b4e-d171e9e896cf

import Mathlib
set_option autoImplicit false
theorem solution {ι : Type} (T : Finset ι) (u v : ι → ℤ) (D : ℝ) (hD1 : 1 ≤ D)
    (hD : ∀ i ∈ T, ((u i - v i).natAbs : ℝ) ≤ D) (Pr : Finset ℕ) (P : ℕ) (hP : 2 ≤ P)
    (hPr : ∀ q ∈ Pr, q.Prime ∧ P ≤ q) :
    (∑ q ∈ Pr, ((T.filter (fun i => u i ≠ v i ∧ (q : ℤ) ∣ u i - v i)).card : ℝ)) ≤
      (T.card : ℝ) * (Real.log D / Real.log P) := by
  classical
  have hPr1 : (1 : ℝ) < P := by exact_mod_cast (show 1 < P by omega)
  have hlogP : 0 < Real.log P := Real.log_pos hPr1
  have one : ∀ i ∈ T, ((Pr.filter (fun q : ℕ => u i ≠ v i ∧ (q : ℤ) ∣ u i - v i)).card : ℝ) ≤
      Real.log D / Real.log P := by
    intro i hi
    by_cases hcc : u i = v i
    · have : Pr.filter (fun q : ℕ => u i ≠ v i ∧ (q : ℤ) ∣ u i - v i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro q _ h; exact h.1 hcc
      rw [this, Finset.card_empty, Nat.cast_zero]
      exact div_nonneg (Real.log_nonneg hD1) hlogP.le
    · set S := Pr.filter (fun q : ℕ => u i ≠ v i ∧ (q : ℤ) ∣ u i - v i)
      have hd : u i - v i ≠ 0 := sub_ne_zero.mpr hcc
      have hdiv : (∏ q ∈ S, q) ∣ (u i - v i).natAbs := by
        apply Finset.prod_primes_dvd
        · intro a ha; rw [Finset.mem_filter] at ha; exact (hPr a ha.1).1.prime
        · intro a ha; rw [Finset.mem_filter] at ha; exact Int.natCast_dvd.mp ha.2.2
      have hpos : 0 < (u i - v i).natAbs := Int.natAbs_pos.mpr hd
      have hpow : P ^ S.card ≤ (u i - v i).natAbs :=
        (Finset.pow_card_le_prod S id P (fun q hq => by
          rw [Finset.mem_filter] at hq; exact (hPr q hq.1).2)).trans (Nat.le_of_dvd hpos hdiv)
      rw [le_div_iff₀ hlogP, ← Real.log_pow]
      apply Real.log_le_log (by positivity)
      calc ((P : ℝ) ^ S.card) ≤ ((u i - v i).natAbs : ℝ) := by exact_mod_cast hpow
        _ ≤ D := hD i hi
  have hswap : (∑ q ∈ Pr, ((T.filter (fun i => u i ≠ v i ∧ (q : ℤ) ∣ u i - v i)).card : ℝ)) =
      ∑ i ∈ T, ((Pr.filter (fun q : ℕ => u i ≠ v i ∧ (q : ℤ) ∣ u i - v i)).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
  rw [hswap]
  calc ∑ i ∈ T, ((Pr.filter (fun q : ℕ => u i ≠ v i ∧ (q : ℤ) ∣ u i - v i)).card : ℝ)
      ≤ ∑ _i ∈ T, Real.log D / Real.log P := Finset.sum_le_sum one
    _ = (T.card : ℝ) * (Real.log D / Real.log P) := by rw [Finset.sum_const, nsmul_eq_mul]
