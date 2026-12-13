-- Prove2me | solution 1 for ThreePrimes.norm_sum_res_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:19:43.632973+00:00
-- url     : https://prove2.me/submissions/931b4043-49aa-40c9-a5c8-ece5d8c57954

import Mathlib
import Definitions.hex_15.hex_b0.Def_TP_ThreePrimes_MajorArcs
import Theorems.hex_4e.hex_d1.Thm_ElliottHalberstam_norm_sum_mul_le_abel_aux

section
open Finset Complex ArithmeticFunction

namespace ThreePrimes

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, ofReal_add]
  rw [← Complex.exp_add]
  ring_nf

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e, Complex.norm_exp]
  simp

end ThreePrimes
end

section
open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius

namespace ThreePrimes

theorem norm_e_sub_one_le (β : ℝ) : ‖e β - 1‖ ≤ 2 * Real.pi * |β| := by
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * β)
  rw [e]
  calc ‖Complex.exp (2 * Real.pi * Complex.I * β) - 1‖
      = ‖Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) - 1‖ := by
        congr 3; push_cast; ring
    _ ≤ ‖(2 * Real.pi * β : ℝ)‖ := this
    _ = 2 * Real.pi * |β| := by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_two]

end ThreePrimes
end

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius
open ThreePrimes
theorem solution (q : ℕ) (b : ℕ) (N : ℕ) (β : ℝ) {E : ℝ}
    (hE : ∀ m ≤ N, |psiMod m q b - m / q.totient| ≤ E) :
    ‖∑ n ∈ (Ioc 0 N).filter (fun n ↦ n % q = b % q), (Λ n : ℂ) * e (n * β) -
      (1 / q.totient : ℂ) * T N β‖ ≤ E * (1 + 2 * Real.pi * |β| * N) := by
  set c : ℕ → ℂ := fun n ↦ ((if n % q = b % q then Λ n else 0 : ℝ) : ℂ) - (1 / q.totient : ℂ)
  have hIoc : Ioc 0 N = Ico 1 (N + 1) := by ext n; simp; omega
  have heq : ∑ n ∈ (Ioc 0 N).filter (fun n ↦ n % q = b % q), (Λ n : ℂ) * e (n * β) -
      (1 / q.totient : ℂ) * T N β = ∑ n ∈ Ico 1 (N + 1), c n * e (n * β) := by
    rw [T, mul_sum, sum_filter, ← sum_sub_distrib, hIoc]
    refine sum_congr rfl fun n _ ↦ ?_
    simp only [c]
    split_ifs <;> push_cast <;> ring
  rw [heq]
  -- partial sums of `c`
  have hpart : ∀ m, 1 ≤ m → m ≤ N + 1 → ‖∑ n ∈ Ico 1 m, c n‖ ≤ E := by
    intro m hm1 hmN
    have hpsi : ∑ n ∈ Ico 1 m, c n =
        ((psiMod ((m - 1 : ℕ) : ℝ) q b - ((m - 1 : ℕ) : ℝ) / q.totient : ℝ) : ℂ) := by
      simp only [c, sum_sub_distrib, sum_const, Nat.card_Ico, psiMod, Nat.floor_natCast]
      have hI : Ico 1 m = Ioc 0 (m - 1) := by ext n; simp; omega
      rw [hI]
      push_cast
      rw [sum_filter]
      congr 1
      · refine sum_congr rfl fun n _ ↦ ?_
        by_cases h : n % q = b % q <;> simp [h, ZMod.natCast_eq_natCast_iff']
      · rw [nsmul_eq_mul]; ring
    rw [hpsi, Complex.norm_real, Real.norm_eq_abs]
    exact hE (m - 1) (by omega)
  have habel := norm_sum_mul_le_abel_aux c (fun n ↦ e (n * β)) E 1 (N + 1) (by omega) hpart
  refine habel.trans ?_
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE 0 (Nat.zero_le _))
  apply mul_le_mul_of_nonneg_left _ hE0
  rw [norm_e]
  gcongr
  calc ∑ n ∈ Ico 1 (N + 1), ‖e (((n + 1 : ℕ) : ℝ) * β) - e (n * β)‖
      ≤ ∑ _n ∈ Ico 1 (N + 1), 2 * Real.pi * |β| := by
        refine sum_le_sum fun n _ ↦ ?_
        have : e (((n + 1 : ℕ) : ℝ) * β) - e (n * β) = e (n * β) * (e β - 1) := by
          rw [mul_sub, ← e_add, mul_one]; congr 2; push_cast; ring
        rw [this, norm_mul, norm_e, one_mul]
        exact norm_e_sub_one_le β
    _ = 2 * Real.pi * |β| * N := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; push_cast; ring
