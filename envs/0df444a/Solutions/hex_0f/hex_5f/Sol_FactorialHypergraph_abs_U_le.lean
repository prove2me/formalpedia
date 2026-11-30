-- Prove2me | solution 1 for FactorialHypergraph.abs_U_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:10:33.898778+00:00
-- url     : https://prove2.me/submissions/0523b4a4-1474-49a2-b6dc-2d328af127e4

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Theorems.hex_3c.hex_3b.Thm_FactorialHypergraph_abs_chi5_le_one
import Theorems.hex_77.hex_98.Thm_FactorialHypergraph_abs_S_sub_S_le
import Theorems.hex_bb.hex_a1.Thm_FactorialHypergraph_abs_T_le
import Theorems.hex_72.hex_1f.Thm_FactorialHypergraph_S_ge
import Theorems.hex_66.hex_bc.Thm_FactorialHypergraph_T_eq_sum
import Theorems.hex_68.hex_08.Thm_FactorialHypergraph_sum_vonMangoldt_div_le
import Theorems.hex_71.hex_25.Thm_FactorialHypergraph_sum_vonMangoldt_le


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) : |U N| ≤ 12 * (2 + 2 * (Real.log 4 + 4)) := by
  have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlog4' : Real.log 4 ≤ 1.4 := by
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    nlinarith [Real.log_two_lt_d9]
  rcases lt_or_ge N 5 with hN | hN
  · -- small `N`: a crude bound suffices
    have h0 : |U N| ≤ ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n / n := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun n hn => ?_)
      simp only [Finset.mem_Icc] at hn
      have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
      rw [abs_div, abs_mul, abs_of_nonneg hΛ, abs_of_nonneg hn0.le]
      gcongr
      nlinarith [abs_chi5_le_one n]
    rcases Nat.eq_zero_or_pos N with rfl | hN1
    · simp only [U, Nat.Icc_eq_range']
      norm_num
      positivity
    · have hm := sum_vonMangoldt_div_le hN1
      have hlogN : Real.log N ≤ Real.log 4 := by
        refine Real.log_le_log (by exact_mod_cast hN1) ?_
        have : (N : ℝ) ≤ 4 := by exact_mod_cast Nat.lt_succ_iff.mp hN
        exact this
      linarith
  · have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hkey : T N - S N * U N
        = ∑ d ∈ Finset.Icc 1 N,
            (chi5 d * ArithmeticFunction.vonMangoldt d / d) * (S (N / d) - S N) := by
      rw [T_eq_sum N, U, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    have hE : |∑ d ∈ Finset.Icc 1 N,
        (chi5 d * ArithmeticFunction.vonMangoldt d / d) * (S (N / d) - S N)|
        ≤ 2 * (Real.log 4 + 4) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hterm : ∀ d ∈ Finset.Icc 1 N,
          |(chi5 d * ArithmeticFunction.vonMangoldt d / d) * (S (N / d) - S N)|
            ≤ 2 * ArithmeticFunction.vonMangoldt d / N := by
        intro d hd
        simp only [Finset.mem_Icc] at hd
        have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
        have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
        have hND : 1 ≤ N / d := (Nat.one_le_div_iff (by omega)).mpr hd.2
        have h1 : |S (N / d) - S N| ≤ 2 / ((N / d : ℕ) + 1) := by
          rw [abs_sub_comm]
          exact abs_S_sub_S_le hND (Nat.div_le_self _ _)
        have hlt : (N : ℝ) < (d : ℝ) * (((N / d : ℕ) : ℝ) + 1) := by
          have e1 := Nat.div_add_mod N d
          have e2 : N % d < d := Nat.mod_lt _ (by omega)
          have e3 : d * (N / d + 1) = d * (N / d) + d := by ring
          have : N < d * (N / d + 1) := by omega
          exact_mod_cast this
        have h2 : (2 : ℝ) / (((N / d : ℕ) : ℝ) + 1) ≤ 2 * d / N := by
          rw [div_le_div_iff₀ (by positivity) hN0]
          nlinarith
        have habs : |chi5 d * ArithmeticFunction.vonMangoldt d / d|
            ≤ ArithmeticFunction.vonMangoldt d / d := by
          rw [abs_div, abs_mul, abs_of_nonneg hΛ, abs_of_nonneg hd0.le]
          gcongr
          nlinarith [abs_chi5_le_one d]
        calc |(chi5 d * ArithmeticFunction.vonMangoldt d / d) * (S (N / d) - S N)|
            = |chi5 d * ArithmeticFunction.vonMangoldt d / d| * |S (N / d) - S N| := abs_mul _ _
          _ ≤ (ArithmeticFunction.vonMangoldt d / d) * (2 * d / N) :=
              mul_le_mul habs (le_trans h1 h2) (abs_nonneg _) (by positivity)
          _ = 2 * ArithmeticFunction.vonMangoldt d / N := by field_simp
      refine le_trans (Finset.sum_le_sum hterm) ?_
      have hrw : ∑ d ∈ Finset.Icc 1 N, 2 * ArithmeticFunction.vonMangoldt d / N
          = (2 / N) * ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
      rw [hrw]
      calc (2 / (N : ℝ)) * ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d
          ≤ (2 / (N : ℝ)) * ((Real.log 4 + 4) * N) :=
            mul_le_mul_of_nonneg_left (sum_vonMangoldt_le N) (by positivity)
        _ = 2 * (Real.log 4 + 4) := by field_simp
    have hSU : |S N * U N| ≤ 2 + 2 * (Real.log 4 + 4) := by
      have he : S N * U N = T N - (T N - S N * U N) := by ring
      rw [he]
      calc |T N - (T N - S N * U N)| ≤ |T N| + |T N - S N * U N| := abs_sub _ _
        _ ≤ 2 + 2 * (Real.log 4 + 4) := by rw [hkey]; exact add_le_add (abs_T_le N) hE
    have hS := S_ge hN
    have hSpos : (0 : ℝ) < S N := by linarith
    have hprod : S N * |U N| = |S N * U N| := by rw [abs_mul, abs_of_pos hSpos]
    nlinarith [abs_nonneg (U N), hSU, hprod, hS]
end FactorialHypergraph
