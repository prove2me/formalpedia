-- Prove2me | solution 1 for Helfgott.ramareMoebius_small_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T06:24:25.627786+00:00
-- url     : https://prove2.me/submissions/4eda6faa-3b4c-41eb-b378-aa98dbdbcdd6

import Mathlib
import Definitions.hex_0f.hex_1a.Def_RS77

open Finset

/-- Verified small range of the Ramaré–Möbius bound.  The kernel-checked segment
certificate `MoebiusCert.Agg.msAll` (package `Def_RS77`) states, after stripping the
invariant, `MBound n` for every `11815 ≤ n < 602112`; flooring `x` and monotonicity of
`log` transfer it to the real variable. -/
theorem solution (x : ℝ) (hx : 11815 ≤ x) (h2 : x ≤ 600000) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| ≤ 0.03 / Real.log x := by
  -- 11815 ≤ ⌊x⌋₊  (this build has no `Nat.le_floor`)
  have hlo : (11815 : ℕ) ≤ ⌊x⌋₊ := by
    rcases Nat.lt_or_ge ⌊x⌋₊ 11815 with h | h
    · have ht := Nat.lt_floor_add_one x
      have : (⌊x⌋₊ : ℝ) + 1 ≤ 11815 := by exact_mod_cast Nat.succ_le_iff.mpr h
      linarith
    · exact h
  -- the discrete certificate at `⌊x⌋₊`
  have hcm : |∑ k ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius k : ℝ) / k|
      * Real.log ((⌊x⌋₊ : ℝ) + 1) ≤ 0.03 := by
    have hb := (MoebiusCert.Agg.msAll (by simp [MoebiusCert.MsInv, MoebiusCert.msum])).1
    have h1 : 1 ≤ ⌊x⌋₊ := by omega
    have hn : ⌊x⌋₊ < 602112 := by
      have h := Nat.floor_le (by linarith : (0 : ℝ) ≤ x)
      have hc : (⌊x⌋₊ : ℝ) < 602112 := by
        calc (⌊x⌋₊ : ℝ) ≤ x := h
          _ ≤ 600000 := h2
          _ < 602112 := by norm_num
      exact_mod_cast hc
    exact hb ⌊x⌋₊ h1 hn hlo
  -- pass from `log (⌊x⌋₊ + 1)` to `log x`
  have hx0 : (1 : ℝ) < x := by linarith
  have hm0 : (1 : ℝ) < (⌊x⌋₊ : ℝ) + 1 := by
    have : (11815 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hlo
    linarith
  have hlx : 0 < Real.log x := Real.log_pos hx0
  have hmono : Real.log x ≤ Real.log ((⌊x⌋₊ : ℝ) + 1) :=
    Real.log_le_log (by linarith) (le_of_lt (Nat.lt_floor_add_one x))
  have hmul : |∑ k ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius k : ℝ) / k| * Real.log x ≤ 0.03 :=
    (mul_le_mul_of_nonneg_left hmono (abs_nonneg _)).trans hcm
  field_simp [hlx.ne']
  linarith
