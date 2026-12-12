-- Prove2me | Definitions.hex_e7.hex_ea.Def_Helfgott_LambdaHelpers2
-- name    : Helfgott_LambdaHelpers2
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T03:00:57.544462+00:00
-- url     : https://prove2.me/theorems/e7eaab6c-b527-5e50-a8d8-0738cb97ebb7
-- title:
--   Chebyshev psi, Abel summation, and log-factorial helpers
-- statement:
--   Mechanical import of an external Lean 4 formalization; see source.
-- source:
--   calr3/ternary-goldbach Prelim/LambdaMu.lean

import Mathlib

open Finset
open ArithmeticFunction (vonMangoldt)
open scoped ArithmeticFunction.vonMangoldt

namespace Helfgott

noncomputable def psiN (n : ℕ) : ℝ := ∑ m ∈ Icc 1 n, (Λ m : ℝ)

theorem psiN_succ (n : ℕ) : psiN (n + 1) = psiN n + Λ (n + 1) := by
  rw [psiN, sum_Icc_succ_top (by omega), psiN]

theorem abel_Ioc (w : ℕ → ℝ) (M N : ℕ) (hMN : M < N) :
    ∑ n ∈ Ioc M N, (Λ n : ℝ) * w n = psiN N * w N - psiN M * w (M + 1) +
      ∑ n ∈ Ioo M N, psiN n * (w n - w (n + 1)) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.lt_or_ge M N with h | h
    · rw [Finset.sum_Ioc_succ_top (by omega), ih h, psiN_succ,
        show Ioo M (N + 1) = insert N (Ioo M N) by ext x; simp; omega,
        sum_insert (by simp)]
      ring
    · have hN : N = M := by omega
      subst hN
      rw [show Ioc N (N + 1) = {N + 1} by ext x; simp only [mem_Ioc, mem_singleton]; omega,
        show Ioo N (N + 1) = ∅ by ext x; simp only [mem_Ioo, Finset.notMem_empty, iff_false]; omega,
        sum_singleton, sum_empty, psiN_succ]
      ring

theorem sum_inv_le_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ j ∈ Ioc a b, (1 : ℝ) / j ≤ Real.log b - Real.log a := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h | h
    · have hab' : a ≤ b := by omega
      rw [Finset.sum_Ioc_succ_top hab']
      have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
      have hl := Real.one_sub_inv_le_log_of_pos (x := ((b : ℝ) + 1) / b) (by positivity)
      rw [Real.log_div (by positivity) hb0.ne'] at hl
      have e : 1 - (((b : ℝ) + 1) / b)⁻¹ = 1 / (b + 1) := by field_simp; ring
      rw [e] at hl
      have := ih hab'
      push_cast; linarith
    · have : a = b + 1 := by omega
      subst this; simp

/-- `log N! ≤ N log N − N + 1 + log N`. -/
theorem sum_log_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Icc 1 N, Real.log m ≤ N * Real.log N - N + 1 + Real.log N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; simp
    have ih := ih hpos
    rw [sum_Icc_succ_top (by omega)]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hpos
    push_cast
    -- `(N+1) log(1 + 1/N) ≥ 1`
    have hl := Real.one_sub_inv_le_log_of_pos (x := ((N : ℝ) + 1) / N) (by positivity)
    rw [Real.log_div (by positivity) hN0.ne'] at hl
    have e : 1 - (((N : ℝ) + 1) / N)⁻¹ = 1 / (N + 1) := by field_simp; ring
    rw [e] at hl
    have : 1 ≤ ((N : ℝ) + 1) * (Real.log (N + 1) - Real.log N) := by
      have h := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ N + 1)
      rwa [show ((N : ℝ) + 1) * (1 / (N + 1)) = 1 by field_simp] at h
    nlinarith


end Helfgott


