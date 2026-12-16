-- Prove2me | solution 1 for QACTC0Aux.bernoulli_block_bound
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T04:14:15.113345+00:00
-- url     : https://prove2.me/submissions/c486d63c-6985-45ed-8483-0a697b478160

import Mathlib

set_option maxHeartbeats 800000

/-- Unconditional standard Bernoulli sandwich for the quantity 1 - (1 - 1/n^2)^m. -/
theorem solution (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ n ^ 2) :
    (m : ℝ) / (2 * (n : ℝ) ^ 2) ≤ 1 - (1 - 1 / (n : ℝ) ^ 2) ^ m ∧
      1 - (1 - 1 / (n : ℝ) ^ 2) ^ m ≤ (m : ℝ) / (n : ℝ) ^ 2 := by
  let x : ℝ := 1 / (n : ℝ) ^ 2
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2pos : 0 < (n : ℝ) ^ 2 := by positivity
  have hn2ge : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    rw [div_le_iff₀ hn2pos]
    simpa using hn2ge
  have hmx : (m : ℝ) * x ≤ 1 := by
    have hmR : (m : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast hm
    have hcast : ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by norm_num
    rw [hcast] at hmR
    have hmR' : (m : ℝ) ≤ (n : ℝ) ^ 2 := by simpa using hmR
    have hinvpos : 0 ≤ ((n : ℝ) ^ 2)⁻¹ := by positivity
    have hmul := mul_le_mul_of_nonneg_right hmR' hinvpos
    have hinv_mul : (n : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹ = 1 := by
      field_simp [hn2pos.ne']
    dsimp [x]
    rw [div_eq_mul_inv]
    nlinarith
  have hupper_base : 1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
    have hb := one_add_mul_le_pow (a := -x) (by nlinarith [hx0, hx1]) m
    simpa [sub_eq_add_neg, mul_neg] using hb
  have hupper : 1 - (1 - x) ^ m ≤ (m : ℝ) * x := by nlinarith [hupper_base]
  have hlower : (m : ℝ) * x / 2 ≤ 1 - (1 - x) ^ m := by
    by_cases hx_eq : x = 1
    · have hmR : (m : ℝ) ≤ 1 := by simpa [hx_eq] using hmx
      have hm01 : m ≤ 1 := by exact_mod_cast hmR
      interval_cases m <;> norm_num [hx_eq]
    · have hxlt : x < 1 := lt_of_le_of_ne hx1 hx_eq
      have hdenpos : 0 < 1 - x := by linarith
      let a : ℝ := x / (1 - x)
      have hapos : 0 ≤ a := by dsimp [a]; positivity
      have hbern := one_add_mul_le_pow (a := a) (by nlinarith [hapos]) m
      have h1a : 1 + a = 1 / (1 - x) := by
        dsimp [a]
        field_simp [hdenpos.ne']
        ring
      have hprod : (1 - x) * (1 + a) = 1 := by
        rw [h1a]
        field_simp [hdenpos.ne']
      have hpowprod : (1 - x) ^ m * (1 + a) ^ m = 1 := by
        rw [← mul_pow, hprod]
        simp
      have hmul_le : (1 - x) ^ m * (1 + (m : ℝ) * a) ≤ 1 := by
        calc
          (1 - x) ^ m * (1 + (m : ℝ) * a)
              ≤ (1 - x) ^ m * (1 + a) ^ m := by
                apply mul_le_mul_of_nonneg_left hbern
                positivity
          _ = 1 := hpowprod
      have hax : x ≤ a := by
        dsimp [a]
        rw [div_eq_mul_inv]
        have hinv : 1 ≤ (1 - x)⁻¹ := (one_le_inv₀ hdenpos).2 (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hinv hx0]
      have hma : (m : ℝ) * x ≤ (m : ℝ) * a := by
        exact mul_le_mul_of_nonneg_left hax (by positivity)
      have hmul_le' : (1 - x) ^ m * (1 + (m : ℝ) * x) ≤ 1 := by
        nlinarith [hmul_le, mul_le_mul_of_nonneg_left hma (by positivity : 0 ≤ (1 - x) ^ m)]
      have hden : 0 < 1 + (m : ℝ) * x := by positivity
      have hpow_le : (1 - x) ^ m ≤ 1 / (1 + (m : ℝ) * x) := by
        rw [le_div_iff₀ hden]
        simpa [mul_comm] using hmul_le'
      have hfrac_eq : 1 - 1 / (1 + (m : ℝ) * x) =
          (m : ℝ) * x / (1 + (m : ℝ) * x) := by
        field_simp [hden.ne']
        ring
      have hfrac : (m : ℝ) * x / (1 + (m : ℝ) * x) ≤ 1 - (1 - x) ^ m := by
        nlinarith
      have hfrac_half : (m : ℝ) * x / 2 ≤ (m : ℝ) * x / (1 + (m : ℝ) * x) := by
        have hmx0 : 0 ≤ (m : ℝ) * x := by positivity
        field_simp [hden.ne']
        nlinarith [hmx, hmx0]
      exact hfrac_half.trans hfrac
  constructor
  · dsimp [x] at hlower
    convert hlower using 1; field_simp [hn2pos.ne']
  · dsimp [x] at hupper
    convert hupper using 1; field_simp [hn2pos.ne']
