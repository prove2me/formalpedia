-- Prove2me | solution 1 for NetFeePlatform.Competition.gChar_three_pos
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:30:25.31988+00:00
-- url     : https://prove2.me/submissions/088d0843-10a3-4900-a8d4-304d0319c711

import Mathlib
import Definitions.hex_93.hex_e9.Def_NetFeePlatform_Competition_Setting
import Definitions.hex_18.hex_0c.Def_NetFeePlatform_Competition_GChar

open NetFeePlatform.Competition

/-- `g(n; 2)` with the cast `(2 : ℝ) - 1 = 1` and `log 1 = 0` evaluated. -/
private lemma gChar_two_eq (γ n : ℝ) :
    gChar γ 2 n = Real.log n - Real.log (1 - n) + 1 / (1 - n) - 2 * γ * n
      - (1 / n - 2 * γ * (1 - n)) := by
  unfold gChar
  have h : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [h, Real.log_one, div_one, sub_zero]

/-- `g(n; 3)` with the cast `(3 : ℝ) - 1 = 2` evaluated. -/
private lemma gChar_three_eq (γ n : ℝ) :
    gChar γ 3 n = Real.log n - Real.log 2 - Real.log (1 - n) + 1 / (1 - n / 2)
      - 2 * γ * (n / 2) - (1 / n - 2 * γ * (1 - n)) := by
  unfold gChar
  have h : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  rw [h]

/-- For `0 < n ≤ 1/2`: `log ((1 - n) / n) ≥ 2 (1 - 2 n)`, from `log (1 + x) ≥ 2 x / (x + 2)`
with `x = (1 - 2 n) / n`. -/
private lemma log_ratio_lower (n : ℝ) (hn0 : 0 < n) (hn2 : n ≤ 1 / 2) :
    2 * (1 - 2 * n) ≤ Real.log (1 - n) - Real.log n := by
  have h1n : 0 < 1 - n := by linarith
  have hx : 0 ≤ (1 - 2 * n) / n := div_nonneg (by linarith) hn0.le
  have h := Real.le_log_one_add_of_nonneg hx
  have e1 : 1 + (1 - 2 * n) / n = (1 - n) / n := by
    field_simp
    ring
  have e2 : 2 * ((1 - 2 * n) / n) / ((1 - 2 * n) / n + 2) = 2 * (1 - 2 * n) := by
    field_simp
    ring
  rw [e1, e2, Real.log_div h1n.ne' hn0.ne'] at h
  exact h

/-- The rational inequality used at the end: on `0 < n ≤ 1/2` with `n (1 - n) ≥ 4/19`,
`1 / (1 - n/2) - 1 / (2 (1 - n)) + n ≥ 7/10`. -/
private lemma rational_lower (n : ℝ) (hn0 : 0 < n) (hn2 : n ≤ 1 / 2)
    (hs : 4 / 19 ≤ n * (1 - n)) :
    7 / 10 ≤ 1 / (1 - n / 2) - 1 / (1 - n) / 2 + n := by
  have h1n : 0 < 1 - n := by linarith
  have h2n : 0 < 1 - n / 2 := by linarith
  have hne1 : 1 - n ≠ 0 := h1n.ne'
  have hne2 : 1 - n / 2 ≠ 0 := h2n.ne'
  have hne3 : 2 - n ≠ 0 := by linarith
  have e : 1 / (1 - n / 2) - 1 / (1 - n) / 2 + n - 7 / 10
      = (n ^ 3 / 2 - 37 / 20 * n ^ 2 + 13 / 10 * n - 1 / 5) / ((1 - n / 2) * (1 - n)) := by
    field_simp
    ring
  -- numerator = (1/4) (n (1 - n) - 4/19) (27/5 - 2 n) + 8/95 - (59/380) n
  have hnum : 0 ≤ n ^ 3 / 2 - 37 / 20 * n ^ 2 + 13 / 10 * n - 1 / 5 := by
    have h27 : 0 ≤ 27 / 5 - 2 * n := by linarith
    have hs' : 0 ≤ n * (1 - n) - 4 / 19 := by linarith
    linarith [mul_nonneg hs' h27]
  have hquot : 0 ≤ 1 / (1 - n / 2) - 1 / (1 - n) / 2 + n - 7 / 10 := by
    rw [e]
    exact div_nonneg hnum (mul_pos h2n h1n).le
  linarith

theorem solution (γ : ℝ) (hlo : 2 * Real.log 2 + 4 / 3 < γ) (hhi : γ ≤ 27 / 8) :
    ∀ n : ℝ, 0 < n → n ≤ 1 / 2 → gChar γ 2 n = 0 → 0 < gChar γ 3 n := by
  intro n hn0 hn2 hg2
  rw [gChar_two_eq] at hg2
  rw [gChar_three_eq]
  -- subtracting the zero equation, `log n`, `log (1 - n)` and `1 / n` drop out
  suffices h : 0 < -Real.log 2 + 1 / (1 - n / 2) - 1 / (1 - n) + γ * n by linarith
  rcases eq_or_lt_of_le hn2 with heq | hlt
  · -- the symmetric zero `n = 1/2`: this is exactly the lower bound on `γ`
    rw [heq]
    have e1 : (1 : ℝ) / (1 - 1 / 2 / 2) = 4 / 3 := by norm_num
    have e2 : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
    rw [e1, e2]
    linarith
  · -- an asymmetric zero `n < 1/2`
    have h1n : 0 < 1 - n := by linarith
    have hy : 0 < 1 - 2 * n := by linarith
    have hL := log_ratio_lower n hn0 hn2
    have hfin := rational_lower n hn0 hn2
    have hlog2 : Real.log 2 < 7 / 10 := by
      have h9 := Real.log_two_lt_d9
      have hc : (0.6931471808 : ℝ) < 7 / 10 := by norm_num
      exact h9.trans hc
    -- abbreviate the reciprocals `A = 1 / n`, `B = 1 / (1 - n)`
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 1 / n := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 / (1 - n) := ⟨_, rfl⟩
    rw [← hA, ← hB] at hg2
    rw [← hB] at hfin
    rw [← hB]
    have hAn : A * n = 1 := by
      rw [hA]
      exact one_div_mul_cancel hn0.ne'
    have hBn : B * (1 - n) = 1 := by
      rw [hB]
      exact one_div_mul_cancel h1n.ne'
    -- `1 / n - 1 / (1 - n) = (1 - 2 n) / (n (1 - n))`
    have hAB : A - B = (1 - 2 * n) * (A * B) := by
      have e : (1 - 2 * n) * (A * B) = A * (B * (1 - n)) - B * (A * n) := by ring
      rw [e, hAn, hBn]
      ring
    -- the zero equation and the logarithm bound give `2 γ ≥ 2 + 1 / (n (1 - n))`
    have hkey : 0 ≤ (1 - 2 * n) * (2 * γ - 2 - A * B) := by
      have e : (1 - 2 * n) * (2 * γ - 2 - A * B)
          = 2 * γ * (1 - 2 * n) - 2 * (1 - 2 * n) - (1 - 2 * n) * (A * B) := by ring
      rw [e, ← hAB]
      linarith
    have hγ : 2 + A * B ≤ 2 * γ := by
      have h0 : 0 ≤ 2 * γ - 2 - A * B := nonneg_of_mul_nonneg_right hkey hy
      linarith
    -- with `γ ≤ 27/8` this forces `n (1 - n) ≥ 4/19`
    have hABle : A * B ≤ 19 / 4 := by linarith
    have hprod : A * B * (n * (1 - n)) = 1 := by
      have e : A * B * (n * (1 - n)) = A * n * (B * (1 - n)) := by ring
      rw [e, hAn, hBn]
      norm_num
    have hspos : 0 < n * (1 - n) := mul_pos hn0 h1n
    have hs : 4 / 19 ≤ n * (1 - n) := by
      have h1 := mul_le_mul_of_nonneg_right hABle hspos.le
      rw [hprod] at h1
      linarith
    -- and, multiplying by `n`, `γ n ≥ n + 1 / (2 (1 - n))`
    have hγn : n + B / 2 ≤ γ * n := by
      have h1 := mul_le_mul_of_nonneg_right hγ hn0.le
      have e : (2 + A * B) * n = 2 * n + B * (A * n) := by ring
      rw [e, hAn] at h1
      linarith
    have hfin' := hfin hs
    linarith
