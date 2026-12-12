-- Prove2me | solution 1 for Helfgott.mertens_large_cert_gap
-- status  : ACCEPTED   (prove)
-- author  : @Barry Zhou
-- created : 2026-12-12T17:47:06.755405+00:00
-- url     : https://prove2.me/submissions/b7bb5ad4-b315-44de-8c42-83e72758b0e1

-- Lean formalization by OpenAI Codex for Barry Zhou.
-- Helfgott (2.13), large range. Keep three complete layers of the floor
-- function above N/4 rather than discarding all of the rounding error.
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Theorems.hex_47.hex_6c.Thm_Helfgott_psi_cert_gap
import Theorems.hex_84.hex_ef.Thm_TaoFivePrimes_dusart_table1_psi_bound_row_23_20261114
import Theorems.hex_c2.hex_c3.Thm_ChebyshevFunctions_sum_log_eq_sum_vonMangoldt_mul_div

open Finset Real
open scoped ArithmeticFunction.vonMangoldt

private noncomputable def A (n : ℕ) : ℝ := ∑ d ∈ Ioc 0 n, Λ d / d

private lemma psi_bounds {x : ℝ} (hx : 2500 ≤ x) :
    0.984 * x ≤ Chebyshev.psi x ∧ Chebyshev.psi x ≤ 1.02 * x := by
  rcases le_or_gt x (10 ^ 10) with h | h
  · have he := abs_le.mp (Helfgott.psi_cert_gap x (by linarith) h)
    have hs : 0.8 * √x ≤ 0.016 * x := by
      linarith [sq_nonneg (√x - 50), Real.sq_sqrt (show 0 ≤ x by linarith)]
    constructor <;> linarith [he.1, he.2]
  · have h23 : exp 23 ≤ x := by
      calc
        exp 23 = exp 1 ^ 23 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (2.72 : ℝ) ^ 23 := pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9]) _
        _ ≤ 10 ^ 10 := by norm_num
        _ ≤ x := h.le
    have he := abs_le.mp (TaoFivePrimes.dusart_table1_psi_bound_row_23_20261114 x h23)
    constructor <;> linarith [he.1, he.2]

private lemma log_step {x : ℝ} (hx : 0 < x) :
    (log (x+1) - log x) * x ≤ 1 := by
  have ha : 0 < x + 1 := by linarith
  have h := log_le_sub_one_of_pos (div_pos ha hx)
  rw [log_div ha.ne' hx.ne'] at h
  have hp := mul_le_mul_of_nonneg_right h hx.le
  rw [sub_mul _ 1, div_mul_cancel₀ _ hx.ne'] at hp
  linarith

private lemma factorial_lower (N : ℕ) :
    (N : ℝ) * log (N + 1) - N ≤ ∑ m ∈ Ioc 0 N, log m := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n)]
    push_cast
    linarith only [ih, log_step (x := (n : ℝ) + 1) (by positivity)]

-- After subtracting the endpoint, the next von Mangoldt term cancels.
private lemma growth {k n : ℕ} (hk : 2500 ≤ k) (hkn : k ≤ n) :
    0.98 * (log n - log k) ≤
      A n - Chebyshev.psi n / n - (A k - Chebyshev.psi k / k) := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h : (2500 : ℝ) ≤ m := by exact_mod_cast hk.trans hm
    have hp : (0 : ℝ) < m := by linarith
    have hq : 0.98 ≤ Chebyshev.psi m / (m + 1) :=
      (le_div_iff₀ (by linarith : (0 : ℝ) < m + 1)).2 (by linarith [(psi_bounds h).1])
    have d : 0.98 * (log ((m : ℝ) + 1) - log m) + Chebyshev.psi m / (m + 1)
        ≤ Chebyshev.psi m / m := by
      apply (le_div_iff₀ hp).2
      have he := div_mul_cancel₀ (Chebyshev.psi m) (show (m : ℝ) + 1 ≠ 0 by linarith)
      linarith only [hq, he, log_step hp]
    have hA : A (m+1) = A m + Λ (m+1) / (↑(m+1) : ℝ) := by
      simp only [A, sum_Ioc_succ_top (Nat.zero_le m)]
    have hψ : Chebyshev.psi (↑(m+1) : ℝ) = Chebyshev.psi m + Λ (m+1) := by
      simp only [Chebyshev.psi, Nat.floor_natCast, sum_Ioc_succ_top (Nat.zero_le m)]
    rw [hA, hψ, add_div]
    push_cast
    linarith only [ih, d]

private lemma sum_cutoff {k N : ℕ} (hk : k ≤ N) (f : ℕ → ℝ) :
    (∑ d ∈ Ioc 0 N, if d ≤ k then f d else 0) = ∑ d ∈ Ioc 0 k, f d := by
  rw [← sum_filter]
  have he : (Ioc 0 N).filter (fun d => d ≤ k) = Ioc 0 k := by
    ext d
    simp only [mem_filter, mem_Ioc]
    omega
  rw [he]

-- For d > N/4, floor(N/d) is exactly the number of multiples d, 2d, 3d ≤ N.
private lemma factorial_upper (N : ℕ) :
    (∑ m ∈ Ioc 0 N, log m) + 3 * Chebyshev.psi (↑(N/4) : ℝ) ≤
      (N : ℝ) * A (N/4) + Chebyshev.psi N +
        Chebyshev.psi (↑(N/2) : ℝ) + Chebyshev.psi (↑(N/3) : ℝ) := by
  rw [ChebyshevFunctions.sum_log_eq_sum_vonMangoldt_mul_div]
  have aux : ∀ d ∈ Ioc 0 N,
      Λ d * (↑(N / d) : ℝ) + 3 * (if d ≤ N/4 then Λ d else 0) ≤
      (N : ℝ) * (if d ≤ N/4 then Λ d / d else 0) + Λ d +
        (if d ≤ N/2 then Λ d else 0) + (if d ≤ N/3 then Λ d else 0) := by
    intro d hd
    have hd0 := (mem_Ioc.mp hd).1
    have hl : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    by_cases h4 : d ≤ N/4
    · rw [if_pos h4, if_pos h4, if_pos (show d ≤ N/2 by omega), if_pos (show d ≤ N/3 by omega)]
      have hdiv : (↑(N/d) : ℝ) ≤ (N : ℝ)/d := by
        apply (le_div_iff₀ (by exact_mod_cast hd0 : (0 : ℝ) < d)).2
        exact_mod_cast Nat.div_mul_le_self N d
      have hmul := mul_le_mul_of_nonneg_left hdiv hl
      rw [← mul_div_assoc, mul_comm (Λ d) (N : ℝ), mul_div_assoc] at hmul
      linarith only [hmul]
    rw [if_neg h4, if_neg h4]
    by_cases h3 : d ≤ N/3
    · have hlt : N/d < 4 := (Nat.div_lt_iff_lt_mul hd0).2 (by omega)
      have hu : (↑(N/d) : ℝ) ≤ 3 := by exact_mod_cast (show N/d ≤ 3 by omega)
      rw [if_pos h3, if_pos (show d ≤ N/2 by omega)]
      linarith only [mul_le_mul_of_nonneg_left hu hl]
    rw [if_neg h3]
    by_cases h2 : d ≤ N/2
    · have hlt : N/d < 3 := (Nat.div_lt_iff_lt_mul hd0).2 (by omega)
      have hu : (↑(N/d) : ℝ) ≤ 2 := by exact_mod_cast (show N/d ≤ 2 by omega)
      rw [if_pos h2]
      linarith only [mul_le_mul_of_nonneg_left hu hl]
    have hlt : N/d < 2 := (Nat.div_lt_iff_lt_mul hd0).2 (by omega)
    have hu : (↑(N/d) : ℝ) ≤ 1 := by exact_mod_cast (show N/d ≤ 1 by omega)
    rw [if_neg h2]
    linarith only [mul_le_mul_of_nonneg_left hu hl]
  have h := sum_le_sum aux
  simp only [sum_add_distrib, ← mul_sum, sum_cutoff (Nat.div_le_self N 4),
    sum_cutoff (Nat.div_le_self N 3), sum_cutoff (Nat.div_le_self N 2)] at h
  simpa only [A, Chebyshev.psi, Nat.floor_natCast] using h

theorem solution {N : ℕ} (h : 10 ^ 4 < N) :
    Real.log (N + 1) - Real.log (3 / √(2 : ℝ)) ≤
      ∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℝ) / n := by
  let k := N / 4
  have hk : 2500 ≤ k := by dsimp [k]; omega
  have hk' : (2500 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := by linarith
  have hN : (10000 : ℝ) < N := by exact_mod_cast (show 10000 < N by omega)
  have hpos : (0 : ℝ) < N := by linarith
  have h4 : 4 * (k : ℝ) ≤ N := by exact_mod_cast (show 4*k ≤ N by dsimp [k]; omega)
  have hr : (N : ℝ) ≤ 4 * k + 3 := by exact_mod_cast (show N ≤ 4*k+3 by dsimp [k]; omega)
  have hlog : 1.386 ≤ log N - log k := by
    have hg := log_le_log (show 0 < 4 * (k : ℝ) by positivity) h4
    rw [log_mul (by norm_num) hp.ne', show (4 : ℝ) = 2 * 2 by norm_num,
        log_mul (by norm_num) (by norm_num)] at hg
    linarith [log_two_gt_d9]
  have hconst : 0.75 ≤ log (3 / √(2 : ℝ)) := by
    rw [log_div (by norm_num) (by positivity), log_sqrt (by norm_num)]
    linarith [log_three_gt_d9, log_two_lt_d9]
  have h2 : (2500 : ℝ) ≤ ↑(N/2) := by exact_mod_cast (show 2500 ≤ N/2 by omega)
  have h3 : (2500 : ℝ) ≤ ↑(N/3) := by exact_mod_cast (show 2500 ≤ N/3 by omega)
  have h2' : 2 * (↑(N/2) : ℝ) ≤ N := by exact_mod_cast (show 2*(N/2) ≤ N by omega)
  have h3' : 3 * (↑(N/3) : ℝ) ≤ N := by exact_mod_cast (show 3*(N/3) ≤ N by omega)
  have hg := growth hk (Nat.div_le_self N 4)
  have hdiff : 0.98 * 1.386 ≤
      A N - Chebyshev.psi N / N - (A k - Chebyshev.psi k / k) := by linarith only [hg,hlog]
  have hmain := mul_le_mul_of_nonneg_right hdiff hpos.le
  have hkψ : Chebyshev.psi k / k ≤ 1.02 := (div_le_iff₀ hp).2 (psi_bounds hk').2
  have hboundary := mul_le_mul_of_nonneg_right hkψ (show 0 ≤ (N : ℝ) - 3*k by linarith)
  have hu := factorial_upper N
  have hlo := factorial_lower N
  rw [show Icc 1 N = Ioc 0 N by ext n; simp only [mem_Icc, mem_Ioc]; omega]
  change log ((N : ℝ) + 1) - log (3 / √(2 : ℝ)) ≤ A N
  apply le_of_mul_le_mul_right _ hpos
  linarith only [hmain, hboundary, div_mul_cancel₀ (Chebyshev.psi k) hp.ne',
    div_mul_cancel₀ (Chebyshev.psi N) hpos.ne', hu, hlo, (psi_bounds h2).2,
    (psi_bounds h3).2, h2', h3', hr, hN, mul_le_mul_of_nonneg_right hconst hpos.le]
