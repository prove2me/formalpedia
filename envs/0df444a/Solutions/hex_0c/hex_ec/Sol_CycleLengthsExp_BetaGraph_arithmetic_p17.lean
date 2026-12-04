-- Prove2me | solution 1 for CycleLengthsExp.BetaGraph.arithmetic_p17
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:47:09.210332+00:00
-- url     : https://prove2.me/submissions/1e0bc858-fe6a-4043-8997-a49af187b5a2

import Mathlib
import Definitions.hex_f6.hex_41.Def_CycleLengthsExp_BetaGraph_Setting

theorem p17_ceil_le {y M : ℝ} (hy : y ≤ M) (hM : 0 ≤ M) : (⌈y⌉₊ : ℝ) ≤ M + 1 := by
  rcases le_or_gt y 0 with h | h
  · rw [Nat.ceil_eq_zero.mpr h]; push_cast; linarith
  · linarith [Nat.ceil_lt_add_one h.le]

theorem solution (β : ℝ) (hβ : 0 < β) (hβ' : β < 1 / 20) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      2 * (⌈Real.logb 2 (β * n)⌉₊ : ℝ) + 1 < (1 / 2 - 10 * β) * n ∧
      2 * (⌈Real.logb (⌊1 / (4 * β)⌋₊ : ℝ) (β * n)⌉₊ : ℝ) + 1 ≤
        25 / Real.logb 2 (1 / β) * Real.logb 2 n := by
  set c : ℝ := 1 / 2 - 10 * β with hc_def
  have hc : 0 < c := by rw [hc_def]; linarith
  set k : ℕ := ⌊1 / (4 * β)⌋₊ with hk_def
  have h5 : (5 : ℝ) < 1 / (4 * β) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have hk5 : (5 : ℝ) ≤ k := by
    have : 5 ≤ k := Nat.le_floor (by exact_mod_cast h5.le)
    exact_mod_cast this
  have hkβ : 1 / β ≤ (k : ℝ) ^ 2 := by
    have h1 : 1 / (4 * β) < k + 1 := Nat.lt_floor_add_one _
    have h2 : 1 / β ≤ 5 * k := by
      have : 1 / β = 4 * (1 / (4 * β)) := by field_simp
      rw [this]
      have : 1 / (4 * β) ≥ 5 := h5.le
      nlinarith
    nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlk : 0 < Real.log k := Real.log_pos (by linarith)
  have hLβ : 0 < Real.log (1 / β) := Real.log_pos (by rw [lt_div_iff₀ hβ]; linarith)
  have hLβk : Real.log (1 / β) ≤ 2 * Real.log k := by
    have := Real.log_le_log (by positivity) hkβ
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  -- eventually log x ≤ ε x
  have hO := Real.isLittleO_log_id_atTop.bound (c := c * Real.log 2 / 8) (by positivity)
  have hO' := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually hO
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log n ≤ c * Real.log 2 / 8 * n ∧ k ≤ n ∧ 4 / c < n ∧ 1 ≤ n := by
    filter_upwards [hO', Filter.eventually_ge_atTop k,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (4 / c),
      Filter.eventually_ge_atTop 1] with n hn h1 h2 h3
    refine ⟨?_, h1, h2, h3⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using (le_abs_self _).trans hn
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨hlog, hkn, hcn, hn1⟩ := hn₀ n hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hβn : β * n ≤ n := by nlinarith
  have hβn0 : 0 < β * n := by positivity
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1'
  constructor
  · have hy : Real.logb 2 (β * n) ≤ Real.log n / Real.log 2 := by
      rw [Real.logb]; gcongr
    have := p17_ceil_le hy (by positivity)
    have hdiv : Real.log n / Real.log 2 ≤ c / 8 * n := by
      rw [div_le_iff₀ hlog2]; linarith
    have : 4 < c * n := by rwa [div_lt_iff₀ hc, mul_comm] at hcn
    linarith
  · have hy : Real.logb k (β * n) ≤ Real.log n / Real.log k := by
      rw [Real.logb]; gcongr
    have hceil := p17_ceil_le hy (by positivity)
    have hkn' : Real.log k ≤ Real.log n :=
      Real.log_le_log (by linarith) (by exact_mod_cast hkn)
    have hR : 25 / Real.logb 2 (1 / β) * Real.logb 2 n = 25 * Real.log n / Real.log (1 / β) := by
      rw [Real.logb, Real.logb]; field_simp
    rw [hR]
    have h1 : 25 * Real.log n / (2 * Real.log k) ≤ 25 * Real.log n / Real.log (1 / β) := by
      gcongr
    have h2 : 2 * (Real.log n / Real.log k + 1) + 1 ≤ 25 * Real.log n / (2 * Real.log k) := by
      rw [div_add_one hlk.ne', mul_div_assoc', div_add_one hlk.ne',
        div_le_div_iff₀ hlk (by positivity)]
      nlinarith
    linarith
