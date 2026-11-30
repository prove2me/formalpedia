-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Arb.final_interval_recovery
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:41:34.650272+00:00
-- url     : https://prove2.me/submissions/2d7ce3db-8689-4c59-a8f1-90361ee04fc1

import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

theorem solution (n : ℕ) (hn : 2 ≤ n) (lo hi : ℝ) (hw : hi - lo < 1 / (n : ℝ) ^ 3)
    (a : ℤ) (b : ℕ) (hb : 1 ≤ b) (hbn : b ≤ n - 1)
    (hlo : lo ≤ (a : ℝ) / b) (hhi : (a : ℝ) / b < hi) :
    -- uniqueness: no other fraction with denominator at most n - 1 lies in [lo, hi)
    (∀ (c : ℤ) (d : ℕ), 1 ≤ d → d ≤ n - 1 → lo ≤ (c : ℝ) / d → (c : ℝ) / d < hi →
      (c : ℝ) / d = (a : ℝ) / b) ∧
    -- recovery: for each denominator d ≤ n - 1 the only candidate is ⌈lo d⌉ / d, ...
    (∀ d : ℕ, 1 ≤ d → d ≤ n - 1 → ((⌈lo * d⌉ : ℤ) : ℝ) / d < hi →
      ((⌈lo * d⌉ : ℤ) : ℝ) / d = (a : ℝ) / b) ∧
    -- ... and at the denominator b it is found
    ((⌈lo * b⌉ : ℤ) : ℝ) / b < hi ∧ ((⌈lo * b⌉ : ℤ) : ℝ) / b = (a : ℝ) / b := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hbnR : (b : ℝ) ≤ (n : ℝ) - 1 := by
    have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [← this]; exact_mod_cast hbn
  -- key: (n-1)^2 < n^3
  have hgap : 1 / (n : ℝ) ^ 3 < 1 / (((n : ℝ) - 1) * ((n : ℝ) - 1)) := by
    apply one_div_lt_one_div_of_lt
    · nlinarith
    · nlinarith
  have huniq : ∀ (c : ℤ) (d : ℕ), 1 ≤ d → d ≤ n - 1 → lo ≤ (c : ℝ) / d → (c : ℝ) / d < hi →
      (c : ℝ) / d = (a : ℝ) / b := by
    intro c d hd hdn hclo hchi
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hdnR : (d : ℝ) ≤ (n : ℝ) - 1 := by
      have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [← this]; exact_mod_cast hdn
    by_contra hne
    have hdiff : |(c : ℝ) / d - (a : ℝ) / b| < 1 / (((n : ℝ) - 1) * ((n : ℝ) - 1)) := by
      rw [abs_lt]; constructor <;> linarith
    -- the difference is a nonzero integer over b d
    have hk : (c : ℝ) / d - (a : ℝ) / b = ((c * b - a * d : ℤ) : ℝ) / ((d : ℝ) * b) := by
      push_cast
      field_simp
    have hknz : (c * b - a * d : ℤ) ≠ 0 := by
      intro h0
      apply hne
      rw [← sub_eq_zero, hk, h0]; simp
    have hk1 : (1 : ℝ) ≤ |((c * b - a * d : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |c * b - a * d| := Int.one_le_abs hknz
      exact_mod_cast this
    have hpos : (0 : ℝ) < (d : ℝ) * b := by positivity
    have hle : (d : ℝ) * b ≤ ((n : ℝ) - 1) * ((n : ℝ) - 1) := by nlinarith
    have : 1 / (((n : ℝ) - 1) * ((n : ℝ) - 1)) ≤ |(c : ℝ) / d - (a : ℝ) / b| := by
      rw [hk, abs_div, abs_of_pos hpos]
      calc 1 / (((n : ℝ) - 1) * ((n : ℝ) - 1)) ≤ 1 / ((d : ℝ) * b) :=
            one_div_le_one_div_of_le hpos hle
        _ ≤ |((c * b - a * d : ℤ) : ℝ)| / ((d : ℝ) * b) := by
            apply div_le_div_of_nonneg_right hk1 hpos.le
    linarith
  have hceil_lo : ∀ d : ℕ, 1 ≤ d → lo ≤ ((⌈lo * d⌉ : ℤ) : ℝ) / d := by
    intro d hd
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    rw [le_div_iff₀ hdR]
    exact Int.le_ceil _
  refine ⟨huniq, fun d hd hdn hlt => huniq _ d hd hdn (hceil_lo d hd) hlt, ?_⟩
  have hbpos : (0 : ℝ) < b := by linarith
  have hle : ((⌈lo * b⌉ : ℤ) : ℝ) / b ≤ (a : ℝ) / b := by
    apply div_le_div_of_nonneg_right _ hbpos.le
    have : lo * b ≤ (a : ℝ) := by rwa [le_div_iff₀ hbpos] at hlo
    have : ⌈lo * b⌉ ≤ a := Int.ceil_le.mpr this
    exact_mod_cast this
  have hlt : ((⌈lo * b⌉ : ℤ) : ℝ) / b < hi := lt_of_le_of_lt hle hhi
  exact ⟨hlt, huniq _ b hb hbn (hceil_lo b hb) hlt⟩
