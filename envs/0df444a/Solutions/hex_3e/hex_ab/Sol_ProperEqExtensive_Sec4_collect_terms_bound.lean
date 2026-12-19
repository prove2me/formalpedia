-- Prove2me | solution 1 for ProperEqExtensive.Sec4.collect_terms_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:35:16.27591+00:00
-- url     : https://prove2.me/submissions/b11667b1-0ac3-4bfa-be10-18294c53d1b2

import Mathlib

namespace ProperEqExtensive.Sec4

theorem collect_terms_bound' {β : Type} (I : Finset β) (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d)
    (hI : I.card ≤ N) (L : ℝ) (hL : 0 ≤ L) (α c : β → ℝ)
    (hα : ∀ i ∈ I, |α i| ≤ L / (2 * N * d)) (hc : ∀ i ∈ I, |c i| ≤ d) :
    L / 2 ≤ L - ∑ i ∈ I, α i * c i ∧ L - ∑ i ∈ I, α i * c i ≤ 2 * L := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hterm : ∀ i ∈ I, |α i * c i| ≤ L / (2 * N) := by
    intro i hi
    rw [abs_mul]
    calc |α i| * |c i| ≤ L / (2 * N * d) * d :=
          mul_le_mul (hα i hi) (hc i hi) (abs_nonneg _) (by positivity)
      _ = L / (2 * N) := by field_simp
  have hsum : |∑ i ∈ I, α i * c i| ≤ L / 2 := by
    calc |∑ i ∈ I, α i * c i| ≤ ∑ i ∈ I, |α i * c i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ I, L / (2 * N) := Finset.sum_le_sum hterm
      _ = I.card * (L / (2 * N)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (L / (2 * N)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); exact_mod_cast hI
      _ = L / 2 := by field_simp
  have h1 := neg_abs_le (∑ i ∈ I, α i * c i)
  have h2 := le_abs_self (∑ i ∈ I, α i * c i)
  constructor <;> linarith

end ProperEqExtensive.Sec4

theorem solution {β : Type} (I : Finset β) (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d)
    (hI : I.card ≤ N) (L : ℝ) (hL : 0 ≤ L) (α c : β → ℝ)
    (hα : ∀ i ∈ I, |α i| ≤ L / (2 * N * d)) (hc : ∀ i ∈ I, |c i| ≤ d) :
    L / 2 ≤ L - ∑ i ∈ I, α i * c i ∧ L - ∑ i ∈ I, α i * c i ≤ 2 * L :=
  ProperEqExtensive.Sec4.collect_terms_bound' I N d hN hd hI L hL α c hα hc
