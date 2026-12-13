-- Prove2me | solution 1 for ThreePrimes.norm_logPrim_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:22:04.547802+00:00
-- url     : https://prove2.me/submissions/dd6e100b-0ae0-45eb-bbe4-d084539301f2

import Mathlib
import Definitions.hex_fc.hex_25.Def_TP_ThreePrimes_ZetaLogSeries

section
open Finset Filter Topology

namespace ThreePrimes

open ElliottHalberstam

theorem norm_cpow_one_sub_le {s : ℂ} (_hs : 1 ≤ s.re) {u : ℝ} (hu : 1 ≤ u) :
    ‖(u : ℂ) ^ (1 - s)‖ = u ^ (1 - s.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp

end ThreePrimes
end

open Finset Filter Topology
open ThreePrimes
open ElliottHalberstam
theorem solution {s : ℂ} (hs : 1 ≤ s.re) (hs1 : 1 ≤ ‖s - 1‖) (j : ℕ) {u : ℝ}
    (hu : 1 ≤ u) :
    ‖logPrim s j u‖ ≤ (j + 1).factorial * (1 + Real.log u) ^ j * u ^ (1 - s.re) := by
  have hlog := Real.log_nonneg hu
  have h1s : 1 ≤ ‖1 - s‖ := by rwa [← norm_neg, neg_sub]
  have hpow0 : 0 ≤ u ^ (1 - s.re) := Real.rpow_nonneg (by linarith) _
  induction j with
  | zero =>
    simp only [logPrim, norm_div, norm_cpow_one_sub_le hs hu, Nat.factorial, pow_zero]
    simpa using div_le_self hpow0 h1s
  | succ j ih =>
    simp only [logPrim]
    refine (norm_sub_le _ _).trans ?_
    have hA : ‖((Real.log u : ℝ) : ℂ) ^ (j + 1) * (u : ℂ) ^ (1 - s) / (1 - s)‖ ≤
        (1 + Real.log u) ^ (j + 1) * u ^ (1 - s.re) := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog,
        norm_cpow_one_sub_le hs hu, div_le_iff₀ (by linarith)]
      have : Real.log u ^ (j + 1) ≤ (1 + Real.log u) ^ (j + 1) :=
        pow_le_pow_left₀ hlog (by linarith) _
      have h0 : 0 ≤ (1 + Real.log u) ^ (j + 1) * u ^ (1 - s.re) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this hpow0]
    have hB : ‖((j + 1 : ℕ) : ℂ) / (1 - s) * logPrim s j u‖ ≤
        (j + 1) * ((j + 1).factorial * (1 + Real.log u) ^ j * u ^ (1 - s.re)) := by
      rw [norm_mul, norm_div, Complex.norm_natCast]
      have : ((j + 1 : ℕ) : ℝ) / ‖1 - s‖ ≤ (j + 1) := by
        rw [div_le_iff₀ (by linarith)]; push_cast; nlinarith
      exact mul_le_mul this ih (norm_nonneg _) (by positivity)
    have hfac : ((j + 1 + 1).factorial : ℝ) = (j + 2) * (j + 1).factorial := by
      push_cast [Nat.factorial_succ]; ring
    have hf1 : (1 : ℝ) ≤ (j + 1).factorial := by exact_mod_cast Nat.factorial_pos _
    have hl1 : (1 + Real.log u) ^ j ≤ (1 + Real.log u) ^ (j + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    rw [hfac]
    have hX : 0 ≤ (1 + Real.log u) ^ j * u ^ (1 - s.re) := by positivity
    have hY : (1 + Real.log u) ^ j * u ^ (1 - s.re) ≤ (1 + Real.log u) ^ (j + 1) * u ^ (1 - s.re) :=
      mul_le_mul_of_nonneg_right hl1 hpow0
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    calc _ ≤ (1 + Real.log u) ^ (j + 1) * u ^ (1 - s.re) +
          (j + 1) * ((j + 1).factorial * (1 + Real.log u) ^ j * u ^ (1 - s.re)) := add_le_add hA hB
      _ ≤ (1 + Real.log u) ^ (j + 1) * u ^ (1 - s.re) +
          (j + 1) * ((j + 1).factorial * ((1 + Real.log u) ^ (j + 1) * u ^ (1 - s.re))) := by
          refine add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ?_ (by positivity))
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hY (by positivity)
      _ ≤ (j + 2) * (j + 1).factorial * (1 + Real.log u) ^ (j + 1) * u ^ (1 - s.re) := by
          have hZ : 0 ≤ (1 + Real.log u) ^ (j + 1) * u ^ (1 - s.re) := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hf1 hZ]
