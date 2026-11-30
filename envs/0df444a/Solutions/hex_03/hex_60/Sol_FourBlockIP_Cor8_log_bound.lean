-- Prove2me | solution 1 for FourBlockIP.Cor8.log_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:30:07.560054+00:00
-- url     : https://prove2.me/submissions/a7dd463b-296c-4828-855d-1344dbe0b814

import Mathlib

namespace FourBlockIP.Cor8Aux

theorem nat_le_two_pow (N : ℕ) : (N : ℝ) ≤ 2 ^ N := by
  exact_mod_cast (Nat.lt_two_pow_self).le

theorem log_bound (N Δ : ℕ) (hN : 1 ≤ N) (hΔ : 2 ≤ Δ) :
    (1 : ℝ) + 2 * ((N : ℝ) * (Real.sqrt N * Δ) ^ N) ≤ (Δ : ℝ) ^ (5 * N ^ 2) := by
  have hΔr : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hΔ1 : (1 : ℝ) ≤ Δ := by linarith
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsq : Real.sqrt N ≤ N := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hsq0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  -- N ≤ Δ^N
  have hNΔ : (N : ℝ) ≤ (Δ : ℝ) ^ N :=
    (nat_le_two_pow N).trans (pow_le_pow_left₀ (by norm_num) hΔr N)
  have h1 : (Real.sqrt N * Δ) ^ N ≤ ((Δ : ℝ) ^ N * Δ) ^ N := by
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_right (hsq.trans hNΔ) (by positivity)
  have h2 : ((Δ : ℝ) ^ N * Δ) ^ N = (Δ : ℝ) ^ (N * N + N) := by
    rw [← pow_succ, ← pow_mul]; ring_nf
  have h3 : (N : ℝ) * (Real.sqrt N * Δ) ^ N ≤ (Δ : ℝ) ^ (N * N + 2 * N) := by
    calc (N : ℝ) * (Real.sqrt N * Δ) ^ N ≤ (Δ : ℝ) ^ N * (Δ : ℝ) ^ (N * N + N) := by
          rw [← h2]; exact mul_le_mul hNΔ h1 (by positivity) (by positivity)
      _ = (Δ : ℝ) ^ (N * N + 2 * N) := by rw [← pow_add]; ring_nf
  have hpos : (1 : ℝ) ≤ (Δ : ℝ) ^ (N * N + 2 * N) := one_le_pow₀ hΔ1
  have h4 : (1 : ℝ) + 2 * ((N : ℝ) * (Real.sqrt N * Δ) ^ N) ≤ (Δ : ℝ) ^ 2 * (Δ : ℝ) ^ (N * N + 2 * N) := by
    have : (4 : ℝ) ≤ (Δ : ℝ) ^ 2 := by nlinarith
    nlinarith
  calc (1 : ℝ) + 2 * ((N : ℝ) * (Real.sqrt N * Δ) ^ N) ≤ (Δ : ℝ) ^ 2 * (Δ : ℝ) ^ (N * N + 2 * N) := h4
    _ = (Δ : ℝ) ^ (N * N + 2 * N + 2) := by rw [← pow_add]; ring_nf
    _ ≤ (Δ : ℝ) ^ (5 * N ^ 2) := pow_le_pow_right₀ hΔ1 (by nlinarith)

theorem log_bound_logb (N Δ : ℕ) (hN : 1 ≤ N) (hΔ : 2 ≤ Δ) :
    (1 : ℝ) + 2 * ((N : ℝ) * (Real.sqrt N * Δ) ^ N) ≤ (Δ : ℝ) ^ (5 * N ^ 2) ∧
    Real.logb 2 ((1 : ℝ) + 2 * ((N : ℝ) * (Real.sqrt N * Δ) ^ N)) ≤
      (5 * N ^ 2 : ℕ) * Real.logb 2 Δ := by
  have h := log_bound N Δ hN hΔ
  refine ⟨h, ?_⟩
  have hpos : (0 : ℝ) < (1 : ℝ) + 2 * ((N : ℝ) * (Real.sqrt N * Δ) ^ N) := by positivity
  rw [← Real.logb_pow]
  exact Real.logb_le_logb_of_le (by norm_num) hpos h

end FourBlockIP.Cor8Aux

theorem solution (N Δ : ℕ) (hN : 1 ≤ N) (hΔ : 2 ≤ Δ) :
    (1 : ℝ) + 2 * ((N : ℝ) * (Real.sqrt N * Δ) ^ N) ≤ (Δ : ℝ) ^ (5 * N ^ 2) ∧
    Real.logb 2 ((1 : ℝ) + 2 * ((N : ℝ) * (Real.sqrt N * Δ) ^ N)) ≤
      (5 * N ^ 2 : ℕ) * Real.logb 2 Δ :=
  FourBlockIP.Cor8Aux.log_bound_logb N Δ hN hΔ
