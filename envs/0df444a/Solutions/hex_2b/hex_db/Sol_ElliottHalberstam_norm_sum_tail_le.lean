-- Prove2me | solution 1 for ElliottHalberstam.norm_sum_tail_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:19:47.943356+00:00
-- url     : https://prove2.me/submissions/45d572e0-1ac6-46eb-9695-19a156213026

import Mathlib
import Definitions.hex_89.hex_bb.Def_EH_DirichletSeriesBounds
import Theorems.hex_d4.hex_e8.Thm_ElliottHalberstam_norm_sum_periodic_Ico_add_le
import Theorems.hex_75.hex_26.Thm_ElliottHalberstam_norm_logPowCpow_sub_le

section
open Finset

namespace ElliottHalberstam

/-- Summation by parts. -/
theorem sum_mul_eq_abel (c g : ℕ → ℂ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Ico a b, c n * g n = (∑ n ∈ Ico a b, c n) * g b
      - ∑ n ∈ Ico a b, (∑ m ∈ Ico a (n + 1), c m) * (g (n + 1) - g n) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    simp only [sum_Ico_succ_top hab, ih]
    ring

/-- Abel's inequality: if the partial sums of `c` from `a` are at most `B`, then
`|∑_{a ≤ n < b} c_n g_n| ≤ B (|g_b| + ∑ |g_{n+1} − g_n|)`. -/
theorem norm_sum_mul_le_abel (c g : ℕ → ℂ) (B : ℝ) (a b : ℕ) (hab : a ≤ b)
    (hB : ∀ k, ‖∑ n ∈ Ico a k, c n‖ ≤ B) :
    ‖∑ n ∈ Ico a b, c n * g n‖ ≤ B * (‖g b‖ + ∑ n ∈ Ico a b, ‖g (n + 1) - g n‖) := by
  rw [sum_mul_eq_abel c g a b hab, mul_add, mul_sum]
  refine (norm_sub_le _ _).trans
    (add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)))
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB b) (norm_nonneg _)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB (n + 1)) (norm_nonneg _)

section Periodic

variable {q : ℕ} [NeZero q]

/-- A `q`-periodic sequence of mean zero and absolute value at most `1` has all partial sums at
most `q`. -/
theorem norm_sum_periodic_Ico_le (f : ZMod q → ℂ) (h0 : ∑ i, f i = 0)
    (h1 : ∀ i, ‖f i‖ ≤ 1) (a b : ℕ) : ‖∑ n ∈ Ico a b, f (n : ZMod q)‖ ≤ q := by
  by_cases hab : a ≤ b
  · have h := norm_sum_periodic_Ico_add_le f h0 h1 a (b - a)
    rwa [show a + (b - a) = b by omega] at h
  · rw [Ico_eq_empty (by omega), sum_empty, norm_zero]
    exact Nat.cast_nonneg q

end Periodic

theorem norm_logPowCpow (j : ℕ) (s : ℂ) {u : ℝ} (hu : 1 ≤ u) :
    ‖logPowCpow j s u‖ = Real.log u ^ j * u ^ (-s.re) := by
  have hu0 : 0 < u := by linarith
  rw [logPowCpow, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg hu), Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.neg_re]

/-- The increment of the weight over `[n, n + 1]`. -/
theorem norm_logPowCpow_succ_sub_le (j : ℕ) {s : ℂ} (hs : 1 ≤ s.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖logPowCpow j s ((n : ℝ) + 1) - logPowCpow j s n‖
      ≤ (j + ‖s‖) * (2 + Real.log n) ^ j / (n : ℝ) ^ 2 := by
  simpa using norm_logPowCpow_sub_le j hs hn (x := (n : ℝ)) (y := (n : ℝ) + 1)
    ⟨le_refl _, by linarith⟩ ⟨by linarith, le_refl _⟩

theorem sqrt_div_sq_le {x : ℝ} (hx : 1 ≤ x) :
    √(x + 1) / (x + 1) ^ 2 ≤ 2 * (1 / √x - 1 / √(x + 1)) := by
  have hx0 : 0 < x := by linarith
  set a := √x with ha
  set b := √(x + 1) with hb
  have ha0 : 0 < a := Real.sqrt_pos.2 hx0
  have hb0 : 0 < b := Real.sqrt_pos.2 (by linarith)
  have ha2 : a ^ 2 = x := Real.sq_sqrt hx0.le
  have hb2 : b ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  rw [← hb2]
  have e1 : b / (b ^ 2) ^ 2 = 1 / b ^ 3 := by field_simp
  have e2 : 2 * (1 / a - 1 / b) = 2 * (b - a) / (a * b) := by field_simp
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (b - a) * (b + a) = 1 := by nlinarith
  have h2 : 1 ≤ 2 * (b - a) * b := by nlinarith [sq_nonneg (b - a)]
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg b), mul_le_mul_of_nonneg_right hab hb0.le]

theorem sum_sqrt_div_sq_le (a M : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) :
    ∑ n ∈ Ico (a + 1) (M + 1), √(n : ℝ) / (n : ℝ) ^ 2 ≤ 2 * (1 / √(a : ℝ) - 1 / √(M : ℝ)) := by
  induction M, haM using Nat.le_induction with
  | base => simp
  | succ M haM ih =>
    rw [sum_Ico_succ_top (by omega)]
    have hM : (1 : ℝ) ≤ M := by exact_mod_cast ha.trans haM
    have h := sqrt_div_sq_le hM
    push_cast
    linarith

theorem norm_logPowCpow_le (j : ℕ) {s : ℂ} (hs : 1 ≤ s.re) {u : ℝ} (hu : 1 ≤ u) :
    ‖logPowCpow j s u‖ ≤ (2 + Real.log u) ^ j / u := by
  rw [norm_logPowCpow j s hu, div_eq_mul_inv, ← Real.rpow_neg_one]
  have h0 := Real.log_nonneg hu
  exact mul_le_mul (pow_le_pow_left₀ h0 (by linarith) j)
    (Real.rpow_le_rpow_of_exponent_le hu (by linarith)) (Real.rpow_nonneg (by linarith) _)
    (by positivity)

section Main

variable {q : ℕ} [NeZero q]

end Main

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution (f : ZMod q → ℂ) (h0 : ∑ i, f i = 0) (h1 : ∀ i, ‖f i‖ ≤ 1) (j : ℕ)
    {s : ℂ} (hs : 1 ≤ s.re) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x : ℝ, 1 ≤ x → (2 + Real.log x) ^ j ≤ K * √x) {N M : ℕ} (hN : 1 ≤ N)
    (hNM : N + 1 ≤ M) :
    ‖∑ n ∈ Ico (N + 1) M, f (n : ZMod q) * logPowCpow j s n‖
      ≤ q * (3 * (j + ‖s‖) * K / √(N : ℝ)) := by
  set D : ℝ := j + ‖s‖ with hD
  have hs1 : 1 ≤ ‖s‖ := hs.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have hD1 : 1 ≤ D := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; rw [hD]; linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast (by omega : N ≤ M)
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsM : 0 < √(M : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsNM : √(N : ℝ) ≤ √(M : ℝ) := Real.sqrt_le_sqrt hNM'
  have hinv : 1 / √(M : ℝ) ≤ 1 / √(N : ℝ) := one_div_le_one_div_of_le hsN hsNM
  have A := norm_sum_mul_le_abel (fun n ↦ f (n : ZMod q)) (fun n ↦ logPowCpow j s n) q (N + 1) M
    hNM (fun k ↦ norm_sum_periodic_Ico_le f h0 h1 _ k)
  refine A.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q))
  have hgM : ‖logPowCpow j s M‖ ≤ K * (1 / √(N : ℝ)) := by
    refine (norm_logPowCpow_le j hs hM1).trans ?_
    calc (2 + Real.log M) ^ j / (M : ℝ) ≤ K * √(M : ℝ) / M :=
          div_le_div_of_nonneg_right (hK _ hM1) (by linarith)
      _ = K * (1 / √(M : ℝ)) := by rw [mul_div_assoc, Real.sqrt_div_self']
      _ ≤ K * (1 / √(N : ℝ)) := mul_le_mul_of_nonneg_left hinv hK0
  have hsum : ∑ n ∈ Ico (N + 1) M, ‖logPowCpow j s (n + 1 : ℕ) - logPowCpow j s n‖
      ≤ D * K * (2 * (1 / √(N : ℝ))) := by
    calc ∑ n ∈ Ico (N + 1) M, ‖logPowCpow j s (n + 1 : ℕ) - logPowCpow j s n‖
        ≤ ∑ n ∈ Ico (N + 1) M, D * K * (√(n : ℝ) / (n : ℝ) ^ 2) := by
          refine sum_le_sum fun n hn ↦ ?_
          have hn1 : 1 ≤ n := by have := (mem_Ico.1 hn).1; omega
          have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          have h := norm_logPowCpow_succ_sub_le j hs hn1
          rw [Nat.cast_add, Nat.cast_one]
          refine h.trans ?_
          rw [hD.symm, mul_div_assoc, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (hK _ hn1') (by positivity)
      _ = D * K * ∑ n ∈ Ico (N + 1) M, √(n : ℝ) / (n : ℝ) ^ 2 := by rw [mul_sum]
      _ ≤ D * K * ∑ n ∈ Ico (N + 1) (M + 1), √(n : ℝ) / (n : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (Nat.le_succ M))
            (fun _ _ _ ↦ by positivity)
      _ ≤ D * K * (2 * (1 / √(N : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := sum_sqrt_div_sq_le N M hN (by omega)
          have h2 : 0 ≤ 1 / √(M : ℝ) := by positivity
          linarith
  have hKD : K * (1 / √(N : ℝ)) ≤ D * K * (1 / √(N : ℝ)) := by
    have : 0 ≤ K * (1 / √(N : ℝ)) := by positivity
    nlinarith
  calc ‖logPowCpow j s M‖ + ∑ n ∈ Ico (N + 1) M, ‖logPowCpow j s (n + 1 : ℕ) - logPowCpow j s n‖
      ≤ K * (1 / √(N : ℝ)) + D * K * (2 * (1 / √(N : ℝ))) := add_le_add hgM hsum
    _ = 3 * D * K / √(N : ℝ) + (K * (1 / √(N : ℝ)) - D * K * (1 / √(N : ℝ))) := by ring
    _ ≤ 3 * D * K / √(N : ℝ) := by linarith
