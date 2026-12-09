-- Prove2me | solution 1 for HKOT23.FiniteDecoder.precision_and_power_budget
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T10:41:54.307738+00:00
-- url     : https://prove2.me/submissions/25e1085f-8b6d-4143-93d1-70531adbb006

import Mathlib

set_option autoImplicit false
set_option linter.all false

private theorem fixed_binary_bound (x : ℝ) (hx : 1 ≤ x) :
    let k := ⌈Real.logb 2 x⌉₊
    x ≤ (2:ℝ)^k ∧ (k:ℝ) ≤ Real.log x / Real.log 2 + 1 := by
  intro k
  have hx' : 0 < x := by linarith
  refine ⟨?_,?_⟩
  · rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hx').mp (Nat.le_ceil _)
  · exact (Nat.ceil_lt_add_one ((Real.logb_nonneg (by norm_num) hx))).le

theorem solution (d : ℕ) (hd : 1 ≤ d) (τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    let x := (d:ℝ)/τ
    let r₀ := Real.sqrt τ/2000
    ∃ f k : ℕ,
      2*(d:ℝ)/(2:ℝ)^f ≤ r₀/((d:ℝ)+1) ∧
      400*(d:ℝ)/Real.sqrt τ ≤ (2:ℝ)^(k+1) ∧
      (f:ℝ)+(k+1:ℕ) ≤
        (2*(Real.log 8000+2)/Real.log 2+3)*(1+Real.log x) := by
  intro x r₀
  have D : (1:ℝ) ≤ d := by exact_mod_cast hd
  have X : 1 ≤ x := (le_div_iff₀ hτ).mpr (by simpa using hτ'.trans D)
  have st : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have sq : (Real.sqrt τ)^2 = τ := Real.sq_sqrt hτ.le
  have s1 : Real.sqrt τ ≤ 1 := by simpa using Real.sqrt_le_sqrt hτ'
  have stout : τ ≤ Real.sqrt τ := by nlinarith
  let f := ⌈Real.logb 2 (8000*x^2)⌉₊
  obtain ⟨hpow,hf⟩ := fixed_binary_bound (8000*x^2) (by nlinarith)
  have hDX : (d:ℝ) ≤ x := by
    apply (le_div_iff₀ hτ).mpr
    exact mul_le_of_le_one_right (by positivity) hτ'
  have hbase : (d:ℝ) ≤ x*Real.sqrt τ := by
    have H := mul_le_mul_of_nonneg_left stout (show 0 ≤ x by linarith)
    calc
      (d:ℝ) = x*τ := by dsimp [x]; field_simp
      _ ≤ _ := H
  refine ⟨f,f,?_,?_,?_⟩
  · have N : 4000*(d:ℝ)*((d:ℝ)+1) ≤ (8000*x^2)*Real.sqrt τ := by
      have H1 : (d:ℝ)+1 ≤ 2*x := by linarith
      have H2 := mul_le_mul hbase H1 (by positivity) (by positivity : 0 ≤ x*Real.sqrt τ)
      nlinarith
    have hnd := N.trans (mul_le_mul_of_nonneg_right hpow st.le)
    dsimp [r₀]
    apply (div_le_div_iff₀ (by positivity) (by positivity : 0 < (d:ℝ)+1)).mpr
    nlinarith
  · apply (div_le_iff₀ st).mpr
    have H : 400*(d:ℝ) ≤ (8000*x^2)*Real.sqrt τ := by
      have E := mul_le_mul_of_nonneg_left hbase (by norm_num : (0:ℝ) ≤ 400)
      have H' : 400*x ≤ 8000*x^2 := by nlinarith
      rw [← mul_assoc] at E
      exact E.trans (mul_le_mul_of_nonneg_right H' st.le)
    rw [pow_succ]
    have H' := H.trans (mul_le_mul_of_nonneg_right hpow st.le)
    nlinarith
  · have hf' : (f:ℝ) ≤ (Real.log 8000+2*Real.log x)/Real.log 2+1 := by
      change (f:ℝ) ≤ Real.log (8000*x^2) / Real.log 2 + 1 at hf
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hf
      simpa using hf
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog : 0 ≤ Real.log x := Real.log_nonneg X
    have hc : 0 ≤ Real.log 8000 := Real.log_nonneg (by norm_num)
    have H : Real.log 8000 + 2*Real.log x ≤ (Real.log 8000+2)*(1+Real.log x) := by
      nlinarith [mul_nonneg hc hlog]
    have HH := (div_le_div_iff_of_pos_right hlog2).mpr H
    push_cast
    calc
      _ ≤ 2*((Real.log 8000+2)*(1+Real.log x)/Real.log 2)+3 := by linarith
      _ ≤ _ := by
        rw [add_mul]
        have := mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hlog
        ring_nf
        linarith
