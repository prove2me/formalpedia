-- Prove2me | solution 1 for ThreePrimes.exists_norm_LSeries_vmLog_one_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:26:13.748051+00:00
-- url     : https://prove2.me/submissions/0a41f692-fe30-4a24-bf42-5fffe6d8c561

import Mathlib
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod
import Definitions.hex_a5.hex_da.Def_TP_ThreePrimes_ZetaDBound
import Theorems.hex_8f.hex_7a.Thm_ElliottHalberstam_exists_le_norm_LSeries_of_sq_eq_one
import Theorems.hex_33.hex_68.Thm_ElliottHalberstam_exists_norm_LSeries_vonMangoldt_logPow_le
import Theorems.hex_8b.hex_f5.Thm_ThreePrimes_exists_norm_LSeries_logPow_le

section
open Finset

open scoped ArithmeticFunction.vonMangoldt

namespace ThreePrimes

open ElliottHalberstam

theorem one_char_apply (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 :=
  MulChar.one_apply (isUnit_of_subsingleton _)

end ThreePrimes
end

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam
theorem solution (k : ℕ) :
    ∃ M > (0 : ℝ), ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖LSeries (fun n : ℕ ↦ (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k) s‖
        ≤ M * ((1 + Real.log ‖s‖) ^ 3 * (s.re - 1) ^ (-(3 / 4 : ℝ))) ^ (k + 1) := by
  obtain ⟨c, hc1, hc⟩ := exists_norm_LSeries_vonMangoldt_logPow_le k
  obtain ⟨cl, hcl, hlow⟩ := exists_le_norm_LSeries_of_sq_eq_one
  choose Cj hCj hj using exists_norm_LSeries_logPow_le
  set C' : ℝ := 1 + ∑ j ∈ range (k + 2), Cj j with hC'
  have hC'j : ∀ j ≤ k + 1, Cj j ≤ C' := by
    intro j hj'
    have : Cj j ≤ ∑ j ∈ range (k + 2), Cj j :=
      single_le_sum (fun i _ ↦ (hCj i).le) (mem_range.2 (by omega))
    rw [hC']; linarith
  have hC'1 : 1 ≤ C' := by
    have : 0 ≤ ∑ j ∈ range (k + 2), Cj j := sum_nonneg fun i _ ↦ (hCj i).le
    rw [hC']; linarith
  set c' : ℝ := min cl 1 with hc'
  have hc'0 : 0 < c' := lt_min hcl one_pos
  refine ⟨c * (C' ^ 2 / c') ^ (k + 1), by positivity, fun s hs hs2 hsim ↦ ?_⟩
  have hsn : 1 ≤ ‖s‖ := hs.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  set Λs : ℝ := 1 + Real.log ‖s‖ with hΛs
  have hΛs1 : 1 ≤ Λs := by have := Real.log_nonneg hsn; rw [hΛs]; linarith
  have hx : 0 < s.re - 1 := by linarith
  have hx1 : s.re - 1 ≤ 1 := by linarith
  have hxp : 0 < (s.re - 1) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  have hxp1 : (s.re - 1) ^ (3 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hx.le hx1 (by norm_num)
  set δ : ℝ := c' * (s.re - 1) ^ (3 / 4 : ℝ) / Λs with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by linarith)]
    have : c' ≤ 1 := min_le_right _ _
    nlinarith
  have hL := hlow 1 (1 : DirichletCharacter ℂ 1) (one_pow 2) s hs hs2 1 one_pos le_rfl hsim
  simp only [Nat.cast_one, one_mul, mul_one] at hL
  have hδL : δ ≤ ‖LSeries (fun n : ℕ ↦ (1 : DirichletCharacter ℂ 1) n) s‖ := by
    refine le_trans ?_ hL
    rw [hδ]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hxp.le)
      (by linarith)
  set P : ℝ := C' * Λs with hP
  have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le hC'1 hΛs1
  have hW : ∀ j ≤ k + 1, ‖LSeries (fun n ↦ (1 : DirichletCharacter ℂ 1) (n : ZMod 1) *
      ((Real.log n : ℝ) : ℂ) ^ j) s‖ ≤ P ^ (j + 1) := by
    intro j hj'
    have e : (fun n : ℕ ↦ (1 : DirichletCharacter ℂ 1) (n : ZMod 1) * ((Real.log n : ℝ) : ℂ) ^ j)
        = fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j := by
      funext n; rw [one_char_apply, one_mul]
    rw [e]
    refine (hj j s hs hsim).trans ?_
    rw [hP, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc Cj j ≤ C' := hC'j j hj'
      _ ≤ C' ^ (j + 1) := le_self_pow₀ hC'1 (by omega)
  have h := hc 1 (1 : DirichletCharacter ℂ 1) s hs P δ hP1 hδ0 hδ1 hδL hW
  have e : (fun n : ℕ ↦ (1 : DirichletCharacter ℂ 1) (n : ZMod 1) * (Λ n : ℂ) *
      ((Real.log n : ℝ) : ℂ) ^ k) = fun n : ℕ ↦ (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k := by
    funext n; rw [one_char_apply, one_mul]
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  have hΛ0 : Λs ≠ 0 := by linarith
  have hx0 : (s.re - 1) ^ (3 / 4 : ℝ) ≠ 0 := hxp.ne'
  rw [hP, hδ, Real.rpow_neg hx.le, mul_assoc, ← mul_pow]
  congr 2
  field_simp
