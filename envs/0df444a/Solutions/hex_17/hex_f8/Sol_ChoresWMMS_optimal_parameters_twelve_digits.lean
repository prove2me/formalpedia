-- Prove2me | solution 1 for ChoresWMMS.optimal_parameters_twelve_digits
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:16:53.516094+00:00
-- url     : https://prove2.me/submissions/3bf9fbb2-3f41-42ba-9211-81b1e31277ae

import Theorems.hex_19.hex_f9.Thm_ChoresWMMS_alpha_star_minimum
import Theorems.hex_f7.hex_fd.Thm_ChoresWMMS_alpha_star_unique_minimizer
import Theorems.hex_d4.hex_fe.Thm_ChoresWMMS_alpha_star_calculus

open Real Finset

namespace ChoresWMMS.OP12

lemma log1p_bounds (u : ℝ) (h0 : 0 ≤ u) (h1 : u < 1) :
    u - u^2/2 + u^3/3 - u^4/4 + u^5/5 - u^6/6 - u^7/(1-u) ≤ Real.log (1 + u) ∧
    Real.log (1 + u) ≤ u - u^2/2 + u^3/3 - u^4/4 + u^5/5 - u^6/6 + u^7/(1-u) := by
  have hab : |(-u)| < 1 := by rw [abs_neg, abs_of_nonneg h0]; exact h1
  have h := abs_log_sub_add_sum_range_le hab 6
  rw [abs_neg, abs_of_nonneg h0, sub_neg_eq_add] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  obtain ⟨hl, hr⟩ := abs_le.mp h
  norm_num at hl hr
  constructor
  · ring_nf at hl hr ⊢; linarith
  · ring_nf at hl hr ⊢; linarith

lemma e_bounds : (363916618873 / 133877442384 : ℝ) - 1 / 10 ^ 20 ≤ Real.exp 1 ∧
    Real.exp 1 ≤ (363916618873 / 133877442384 : ℝ) + 1 / 10 ^ 20 := by
  have := Real.exp_one_near_20
  obtain ⟨h1, h2⟩ := abs_le.mp this
  constructor <;> linarith

/-- Lower bound on `log a` via `log a = 1 + log (a / e)`. -/
lemma log_lower (a u : ℝ) (h0 : 0 ≤ u) (h1 : u < 1)
    (hau : (1 + u) * ((363916618873 / 133877442384 : ℝ) + 1 / 10 ^ 20) ≤ a) :
    1 + (u - u^2/2 + u^3/3 - u^4/4 + u^5/5 - u^6/6 - u^7/(1-u)) ≤ Real.log a := by
  have he := e_bounds.2
  have hepos := Real.exp_pos 1
  have hu1 : 0 < 1 + u := by linarith
  have hle : 1 + u ≤ a / Real.exp 1 := by
    rw [le_div_iff₀ hepos]
    have := mul_le_mul_of_nonneg_left he hu1.le
    linarith
  have ha : 0 < a / Real.exp 1 := lt_of_lt_of_le hu1 hle
  have hapos : 0 < a := by
    have := div_pos_iff.mp ha
    rcases this with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · linarith
  have hlog : Real.log (1 + u) ≤ Real.log (a / Real.exp 1) := Real.log_le_log hu1 hle
  rw [Real.log_div hapos.ne' hepos.ne', Real.log_exp] at hlog
  have := (log1p_bounds u h0 h1).1
  linarith

lemma log_upper (b u : ℝ) (h0 : 0 ≤ u) (h1 : u < 1)
    (hbu : b ≤ (1 + u) * ((363916618873 / 133877442384 : ℝ) - 1 / 10 ^ 20)) (hb : 0 < b) :
    Real.log b ≤ 1 + (u - u^2/2 + u^3/3 - u^4/4 + u^5/5 - u^6/6 + u^7/(1-u)) := by
  have he := e_bounds.1
  have hepos := Real.exp_pos 1
  have hu1 : 0 < 1 + u := by linarith
  have hle : b / Real.exp 1 ≤ 1 + u := by
    rw [div_le_iff₀ hepos]
    have := mul_le_mul_of_nonneg_left he hu1.le
    linarith
  have hb' : 0 < b / Real.exp 1 := div_pos hb hepos
  have hlog : Real.log (b / Real.exp 1) ≤ Real.log (1 + u) := Real.log_le_log hb' hle
  rw [Real.log_div hb.ne' hepos.ne', Real.log_exp] at hlog
  have := (log1p_bounds u h0 h1).2
  linarith

noncomputable def k (y : ℝ) : ℝ := y ^ 2 - (1 + y) * (1 + Real.log y)

lemma k_neg {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : k x < 0 := by
  unfold k
  have hx : 0 < x := by linarith
  have hl : 1 - x⁻¹ ≤ Real.log x := Real.one_sub_inv_le_log_of_pos hx
  have h3 : (1 + x) * (2 - x⁻¹) ≤ (1 + x) * (1 + Real.log x) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h4 : (1 + x) * (2 - x⁻¹) = 2 + 2 * x - 1 - x⁻¹ := by field_simp; ring
  have h5 : x ^ 2 - 2 * x - 1 + x⁻¹ < 0 := by
    have : x * (x ^ 2 - 2 * x - 1 + x⁻¹) = x ^ 3 - 2 * x ^ 2 - x + 1 := by field_simp
    have h6 : x ^ 3 - 2 * x ^ 2 - x + 1 < 0 := by
      nlinarith [mul_nonneg (show 0 ≤ x ^ 2 - 1 by nlinarith) (show 0 ≤ 2 - x by linarith)]
    by_contra hc
    push Not at hc
    nlinarith
  linarith

lemma k_strict {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) : k a < k b := by
  unfold k
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hl : Real.log b - Real.log a ≤ (b - a) / a := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    have e : b / a - 1 = (b - a) / a := by field_simp
    linarith
  have hla : Real.log a ≤ a - 1 := Real.log_le_sub_one_of_pos ha0
  have hd : 0 < b - a := by linarith
  set q := (b - a) / a with hq
  have hqa : q * a = b - a := by rw [hq]; field_simp
  have key : (b ^ 2 - (1 + b) * (1 + Real.log b)) - (a ^ 2 - (1 + a) * (1 + Real.log a)) =
      (b - a) * (a + b) - (b - a) - (1 + b) * (Real.log b - Real.log a) - (b - a) * Real.log a := by
    ring
  have h1 : (1 + b) * (Real.log b - Real.log a) ≤ (1 + b) * q :=
    mul_le_mul_of_nonneg_left hl (by linarith)
  have h2 : (b - a) * Real.log a ≤ (b - a) * (a - 1) := mul_le_mul_of_nonneg_left hla hd.le
  have h4 : (1 + b) * q < (b - a) * b := by
    have hab' : 1 + b < b * a := by nlinarith
    have : (b - a) * (1 + b) < (b - a) * (b * a) := mul_lt_mul_of_pos_left hab' hd
    nlinarith
  nlinarith

/-- Root bracket for eq. (32) to `5·10⁻¹¹`. -/
lemma root_bracket (x : ℝ) (hx : 1 < x) (h : x ^ 2 = (1 + x) * (1 + Real.log x)) :
    (2.7410259189057 : ℝ) < x ∧ x < 2.7410259189062 := by
  have hk : k x = 0 := by unfold k; linarith
  have ka : k 2.7410259189057 < 0 := by
    have hl := log_lower 2.7410259189057 0.008367083283468094 (by norm_num) (by norm_num) (by norm_num)
    unfold k
    have : (2.7410259189057 : ℝ) ^ 2 <
        (1 + 2.7410259189057) * (1 + (1 + ((0.008367083283468094 : ℝ) - 0.008367083283468094 ^ 2 / 2 +
          0.008367083283468094 ^ 3 / 3 - 0.008367083283468094 ^ 4 / 4 + 0.008367083283468094 ^ 5 / 5 -
          0.008367083283468094 ^ 6 / 6 - 0.008367083283468094 ^ 7 / (1 - 0.008367083283468094)))) := by
      norm_num
    have := mul_le_mul_of_nonneg_left (add_le_add_left hl 1) (show (0 : ℝ) ≤ 1 + 2.7410259189057 by norm_num)
    linarith
  have kb : 0 < k 2.7410259189062 := by
    have hl := log_upper 2.7410259189062 0.008367083283652035 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    unfold k
    have : (1 + 2.7410259189062) * (1 + (1 + ((0.008367083283652035 : ℝ) - 0.008367083283652035 ^ 2 / 2 +
          0.008367083283652035 ^ 3 / 3 - 0.008367083283652035 ^ 4 / 4 + 0.008367083283652035 ^ 5 / 5 -
          0.008367083283652035 ^ 6 / 6 + 0.008367083283652035 ^ 7 / (1 - 0.008367083283652035)))) <
        (2.7410259189062 : ℝ) ^ 2 := by
      norm_num
    have := mul_le_mul_of_nonneg_left (add_le_add_left hl 1) (show (0 : ℝ) ≤ 1 + 2.7410259189062 by norm_num)
    linarith
  have hx2 : 2 < x := by
    by_contra hc; push Not at hc
    have := k_neg hx.le hc; linarith
  constructor
  · by_contra hc; push Not at hc
    rcases eq_or_lt_of_le hc with e | e
    · rw [e] at hk; linarith
    · have := k_strict hx2.le e; linarith
  · by_contra hc; push Not at hc
    rcases eq_or_lt_of_le hc with e | e
    · rw [← e] at hk; linarith
    · have := k_strict (by norm_num) e; linarith

lemma exp_lower (v : ℝ) (hv : 0 ≤ v) :
    ∑ i ∈ range 10, v ^ i / (i.factorial : ℝ) ≤ Real.exp v := Real.sum_le_exp_of_nonneg hv 10

lemma exp_upper (v : ℝ) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    Real.exp v ≤ ∑ i ∈ range 10, v ^ i / (i.factorial : ℝ) + v ^ 10 * (11 / (3628800 * 10)) := by
  have h := Real.exp_bound (x := v) (by rw [abs_of_nonneg hv]; exact hv1) (n := 10) (by norm_num)
  rw [abs_of_nonneg hv] at h
  have := (abs_le.mp h).2
  norm_num [Nat.factorial] at this ⊢
  linarith

end ChoresWMMS.OP12

open ChoresWMMS.OP12

theorem solution (ρs rs : ℝ) (h1 : 1 < ρs) (h2 : ρs < rs)
    (hmin : ∀ ρ r : ℝ, 1 < ρ → ρ < r →
      ρs + (1 + Real.log (rs / ρs)) / ((1 + Real.log ρs) / ρs - 1 / rs) ≤
        ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r)) :
    (1.1024340960285 : ℝ) < ρs ∧ ρs < 1.1024340960286 ∧ (3.021800431099 : ℝ) < rs ∧ rs < 3.021800431101 := by
  -- the minimizer is the one of `alpha_star_minimum`, so `x = rs/ρs` solves eq. (32)
  obtain ⟨ρ1, r1, h11, h12, hmin1, -, hx1⟩ := ChoresWMMS.alpha_star_minimum
  obtain ⟨p, -, huniq⟩ := ChoresWMMS.alpha_star_unique_minimizer
  have e1 := huniq (ρs, rs) ⟨h1, h2, hmin⟩
  have e2 := huniq (ρ1, r1) ⟨h11, h12, hmin1⟩
  have e3 : (ρs, rs) = (ρ1, r1) := e1.trans e2.symm
  simp only [Prod.mk.injEq] at e3
  obtain ⟨rfl, rfl⟩ := e3
  have hρpos : 0 < ρs := by linarith
  obtain ⟨x, hxdef⟩ : ∃ x, x = rs / ρs := ⟨_, rfl⟩
  have hrs : rs = ρs * x := by rw [hxdef]; field_simp
  rw [← hxdef] at hx1
  have hx : 1 < x := by rw [hxdef, one_lt_div hρpos]; exact h2
  subst hrs
  -- interior minimality in the second coordinate
  obtain ⟨hcalc1, hcalc2, -, -, -⟩ := ChoresWMMS.alpha_star_calculus
  set φ := fun y : ℝ => y * (1 + Real.log y) / ((1 + Real.log ρs) * y - 1) with hφ
  have hloc : IsLocalMin φ x := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hy1 : (1 : ℝ) < y := hy
    have hm := hmin ρs (ρs * y) h1 (by nlinarith)
    rw [hcalc1 ρs x h1 hx, hcalc1 ρs y h1 hy1] at hm
    have : 1 + φ x ≤ 1 + φ y := le_of_mul_le_mul_left hm hρpos
    linarith
  have hd := hloc.hasDerivAt_eq_zero (hcalc2 ρs x h1 hx)
  have hlogρ : 0 < Real.log ρs := Real.log_pos h1
  have hden : (1 + Real.log ρs) * x - 1 ≠ 0 := by nlinarith
  rw [div_eq_zero_iff] at hd
  rcases hd with hd | hd
  · -- critical point: `x (1 + log ρs) = 2 + log x`
    have hxpos : 0 < x := by linarith
    have hl : Real.log x = x ^ 2 / (1 + x) - 1 := by field_simp; linarith
    have hlogρ' : Real.log ρs = 1 / (x * (1 + x)) := by
      have : Real.log ρs = (2 + Real.log x) / x - 1 := by
        field_simp; linarith
      rw [this, hl]; field_simp; ring
    have hρ : ρs = Real.exp (1 / (x * (1 + x))) := by
      rw [← hlogρ', Real.exp_log hρpos]
    obtain ⟨hxa, hxb⟩ := root_bracket x hx hx1
    have hv1 : (0.09752054970727084352 : ℝ) ≤ 1 / (x * (1 + x)) := by
      have : 1 / ((2.7410259189062 : ℝ) * (1 + 2.7410259189062)) ≤ 1 / (x * (1 + x)) := by
        apply one_div_le_one_div_of_le (by positivity)
        have := mul_lt_mul'' hxb (show 1 + x < 1 + 2.7410259189062 by linarith) hxpos.le (by linarith)
        linarith
      have h' : (0.09752054970727084352 : ℝ) ≤ 1 / ((2.7410259189062 : ℝ) * (1 + 2.7410259189062)) := by
        norm_num
      linarith
    have hv2 : 1 / (x * (1 + x)) ≤ (0.09752054970730166652 : ℝ) := by
      have : 1 / (x * (1 + x)) ≤ 1 / ((2.7410259189057 : ℝ) * (1 + 2.7410259189057)) := by
        apply one_div_le_one_div_of_le (by positivity)
        have := mul_lt_mul'' hxa (show 1 + 2.7410259189057 < 1 + x by linarith) (by norm_num) (by norm_num)
        linarith
      have h' : 1 / ((2.7410259189057 : ℝ) * (1 + 2.7410259189057)) ≤ (0.09752054970730166652 : ℝ) := by
        norm_num
      linarith
    have hE1 : ∑ i ∈ Finset.range 10, (0.09752054970727084352 : ℝ) ^ i / (i.factorial : ℝ) ≤ ρs := by
      rw [hρ]; exact le_trans (exp_lower _ (by norm_num)) (Real.exp_le_exp.mpr hv1)
    have hE2 : ρs ≤ ∑ i ∈ Finset.range 10, (0.09752054970730166652 : ℝ) ^ i / (i.factorial : ℝ) +
        (0.09752054970730166652 : ℝ) ^ 10 * (11 / (3628800 * 10)) := by
      rw [hρ]; exact le_trans (Real.exp_le_exp.mpr hv2) (exp_upper _ (by norm_num) (by norm_num))
    clear_value φ
    clear hmin hmin1 huniq hloc hcalc1 hcalc2 hρ hlogρ' hl
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hE1 hE2
    norm_num at hE1 hE2
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · have := mul_le_mul hE1 hxa.le (by norm_num) hρpos.le
      norm_num at this
      linarith
    · have := mul_le_mul hE2 hxb.le hxpos.le (by norm_num)
      norm_num at this
      linarith
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp hd) hden
