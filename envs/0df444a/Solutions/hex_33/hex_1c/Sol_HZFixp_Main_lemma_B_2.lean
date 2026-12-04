-- Prove2me | solution 1 for HZFixp.Main.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:39:22.739123+00:00
-- url     : https://prove2.me/submissions/b2178e35-98f5-4c25-88e8-76d40d23e1d0

import Mathlib
import Definitions.hex_ca.hex_e3.Def_HZFixp_Main_Gates

open HZFixp.Main

/-- Derivative of `f = 1/Q − y` of the reciprocal gate in `y`. -/
theorem recF_hasDerivAt {κ c β T y A : ℝ} (h1 : y + 100 * T ≠ 0)
    (h2 : recD κ c β T / T * y + (T + β) * A ≠ 0) (hQ : recQ κ c β T y A ≠ 0) :
    HasDerivAt (fun t => recF κ c β T t A)
      (-((101 * T / (T + β)) * (-1 / (y + 100 * T) ^ 2)
          - (κ / (T + β)) * (-(recD κ c β T / T) / (recD κ c β T / T * y + (T + β) * A) ^ 2))
        / recQ κ c β T y A ^ 2 - 1) y := by
  have d1 : HasDerivAt (fun t => t + 100 * T) 1 y := (hasDerivAt_id y).add_const _
  have d2 : HasDerivAt (fun t => recD κ c β T / T * t + (T + β) * A) (recD κ c β T / T) y := by
    simpa using ((hasDerivAt_id y).const_mul (recD κ c β T / T)).add_const ((T + β) * A)
  have dQ : HasDerivAt (fun t => recQ κ c β T t A)
      ((101 * T / (T + β)) * (-1 / (y + 100 * T) ^ 2)
        - (κ / (T + β)) * (-(recD κ c β T / T) / (recD κ c β T / T * y + (T + β) * A) ^ 2)) y := by
    have e : (fun t => recQ κ c β T t A) = fun t =>
        (101 * T / (T + β)) * (t + 100 * T)⁻¹
          - (κ / (T + β)) * (recD κ c β T / T * t + (T + β) * A)⁻¹ := by
      funext t; simp [recQ, div_eq_mul_inv]
    rw [e]
    exact ((d1.inv h1).const_mul _).sub ((d2.inv h2).const_mul _)
  have e : (fun t => recF κ c β T t A) = fun t => (recQ κ c β T t A)⁻¹ - t := by
    funext t; simp [recF, one_div]
  rw [e]
  exact ((dQ.inv hQ).sub (hasDerivAt_id y)).congr_deriv (by ring)

theorem recQ_lower (κ c β u A R y : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hA : 0 < A) (hT1 : 1 ≤ R)
    (hT : 20 * (u + |β|) ≤ R) (hv : κ / (A + c) + β ≤ u) (hy₁ : 999 / 1000 * R ≤ y)
    (hy₂ : y ≤ 1001 / 1000 * R) (hu : 0 < u) :
    9 / 10 / R < recQ κ c β R y A := by
  have hAc : 0 < A + c := by linarith
  have hβ := abs_le.1 (show |β| ≤ R / 20 by linarith)
  have habs := abs_nonneg β
  set s := R + β with hs
  clear_value s
  have hs1 : (95/100) * R ≤ s := by linarith
  have hs2 : s ≤ (105/100) * R := by linarith
  have hs0 : 0 < s := by linarith
  set v := κ / (A + c) with hvdef
  clear_value v
  have hκv : κ = v * (A + c) := by rw [hvdef]; field_simp
  have hv0 : 0 < v := by rw [hvdef]; exact div_pos hκ hAc
  have hR0 : 0 < R := by linarith
  have hy0 : 0 < y := by linarith
  have hy100 : 0 < y + 100 * R := by linarith
  have hp : 0 < recD κ c β R / R := by
    unfold recD; rw [← hs]; exact div_pos (by have := mul_nonneg hs0.le hc; linarith) hR0
  set p := recD κ c β R / R with hpdef
  clear_value p
  have hpe : p = (κ + s * c) / R := by rw [hpdef]; unfold recD; rw [← hs]
  set E := p * y + s * A with hE
  clear_value E
  have hE0 : 0 < E := by rw [hE]; have := mul_pos hp hy0; have := mul_pos hs0 (by linarith : 0 < A); linarith
  -- E ≥ (999/1000) (κ + s (A + c))
  have hEl : (999/1000) * (κ + s * (A + c)) ≤ E := by
    have : (999/1000) * (κ + s * c) ≤ p * y := by
      have hyR : 999 / 1000 ≤ y / R := by rw [le_div_iff₀ hR0]; linarith
      have h0 : 0 ≤ κ + s * c := by have := mul_nonneg hs0.le hc; linarith
      calc (999/1000) * (κ + s * c) ≤ (κ + s * c) * (y / R) := by nlinarith
        _ = p * y := by rw [hpe]; ring
    nlinarith
  have hQe : recQ κ c β R y A = 101 * R / s / (y + 100 * R) - κ / s / E := by
    unfold recQ; rw [← hs, hE, hpdef]
  -- s·Q ≥ 101/(101001/1000) − v/((999/1000) s)
  have t1 : 101 / (101001/1000) ≤ 101 * R / (y + 100 * R) := by
    rw [div_le_div_iff₀ (by norm_num) hy100]; nlinarith
  have t2 : κ / E ≤ v / ((999/1000) * s) := by
    rw [div_le_div_iff₀ hE0 (by positivity), hκv]
    have : (999/1000) * (v * (A + c) + s * (A + c)) ≤ E := by rw [← hκv]; exact hEl
    have h4 : 0 ≤ (A + c) * v := by positivity
    nlinarith
  have hsQ : s * recQ κ c β R y A = 101 * R / (y + 100 * R) - κ / E := by
    rw [hQe]; field_simp
  have hQlow : 101 / (101001/1000) - v / ((999/1000) * s) ≤ s * recQ κ c β R y A := by
    rw [hsQ]; linarith
  have hvs : v / ((999/1000) * s) = v / (999/1000) / s := by ring
  have hQ9 : (9/10) / R < recQ κ c β R y A := by
    have key : (9/10) * s * s < R * (101 / (101001/1000) * s - v / (999/1000)) := by
      have hRv : R * (v / (999/1000)) ≤ R * ((u - β) / (999/1000)) :=
        mul_le_mul_of_nonneg_left (by linarith) hR0.le
      have hb2 : β ^ 2 ≤ R / 20 * |β| := by
        rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (by linarith) habs
      have hRb1 : -(R * |β|) ≤ R * β := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le β) hR0.le
      have hRu : R * (u + |β|) ≤ R * (R / 20) := mul_le_mul_of_nonneg_left (by linarith) hR0.le
      have hR2 : 0 < R * R := mul_pos hR0 hR0
      have hRa : 0 ≤ R * |β| := mul_nonneg hR0.le habs
      rw [hs]
      linarith
    have h5 : 101 / (101001/1000) * s - v / (999/1000) ≤ s * (s * recQ κ c β R y A) := by
      have := mul_le_mul_of_nonneg_left hQlow hs0.le
      rw [hvs, mul_sub, mul_div_cancel₀ _ hs0.ne'] at this
      linarith
    rw [div_lt_iff₀ hR0]
    have h6 := mul_le_mul_of_nonneg_left h5 hR0.le
    by_contra hc'
    push Not at hc'
    have h7 := mul_le_mul_of_nonneg_left hc' (sq_nonneg s)
    linarith
  exact hQ9

theorem recF_deriv_lt (κ c β u A R y : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hA : 0 < A) (hT1 : 1 ≤ R)
    (hT : 20 * (u + |β|) ≤ R) (hv : κ / (A + c) + β ≤ u) (hy₁ : 999 / 1000 * R ≤ y)
    (hy₂ : y ≤ 1001 / 1000 * R) (hu : 0 < u) (hQ9 : 9 / 10 / R < recQ κ c β R y A) :
    deriv (fun t => recF κ c β R t A) y < -(98 / 100) := by
  have hAc : 0 < A + c := by linarith
  have hβ := abs_le.1 (show |β| ≤ R / 20 by linarith)
  have habs := abs_nonneg β
  set s := R + β with hs
  clear_value s
  have hs1 : (95/100) * R ≤ s := by linarith
  have hs2 : s ≤ (105/100) * R := by linarith
  have hs0 : 0 < s := by linarith
  set v := κ / (A + c) with hvdef
  clear_value v
  have hκv : κ = v * (A + c) := by rw [hvdef]; field_simp
  have hv0 : 0 < v := by rw [hvdef]; exact div_pos hκ hAc
  have hR0 : 0 < R := by linarith
  have hy0 : 0 < y := by linarith
  have hy100 : 0 < y + 100 * R := by linarith
  have hp : 0 < recD κ c β R / R := by
    unfold recD; rw [← hs]; exact div_pos (by have := mul_nonneg hs0.le hc; linarith) hR0
  set p := recD κ c β R / R with hpdef
  clear_value p
  have hpe : p = (κ + s * c) / R := by rw [hpdef]; unfold recD; rw [← hs]
  set E := p * y + s * A with hE
  clear_value E
  have hE0 : 0 < E := by rw [hE]; have := mul_pos hp hy0; have := mul_pos hs0 (by linarith : 0 < A); linarith
  have hQ0 : 0 < recQ κ c β R y A := lt_trans (by positivity) hQ9
  rw [(recF_hasDerivAt hy100.ne' (by rw [← hs, ← hpdef, ← hE]; exact hE0.ne') hQ0.ne').deriv]
  rw [← hs, ← hpdef, ← hE]
  set Q := recQ κ c β R y A
  clear_value Q
  -- −Q′ ≤ 101R/(s(y+100R)²) < (2/100) (0.9/R)² < (2/100) Q²
  have hneg : -(101 * R / s * (-1 / (y + 100 * R) ^ 2) - κ / s * (-p / E ^ 2))
      ≤ 101 * R / s / (y + 100 * R) ^ 2 := by
    have : 0 ≤ κ / s * (p / E ^ 2) := by positivity
    have e : -(101 * R / s * (-1 / (y + 100 * R) ^ 2) - κ / s * (-p / E ^ 2))
        = 101 * R / s / (y + 100 * R) ^ 2 - κ / s * (p / E ^ 2) := by ring
    linarith
  have hsmall : 101 * R / s / (y + 100 * R) ^ 2 < (2/100) * Q ^ 2 := by
    have hQ2 : ((9/10) / R) ^ 2 < Q ^ 2 := pow_lt_pow_left₀ hQ9 (by positivity) (by norm_num)
    have : 101 * R / s / (y + 100 * R) ^ 2 < (2/100) * ((9/10) / R) ^ 2 := by
      have hyy : (100999/1000) * R ≤ y + 100 * R := by linarith
      have h6 : ((100999/1000) * R) ^ 2 ≤ (y + 100 * R) ^ 2 := pow_le_pow_left₀ (by positivity) hyy 2
      have h7 : (95/100) * R * ((100999/1000) * R) ^ 2 ≤ s * (y + 100 * R) ^ 2 :=
        mul_le_mul hs1 h6 (by positivity) hs0.le
      have h8 : 0 < R ^ 2 := by positivity
      have hK : 0 < (95/100) * R * ((100999/1000) * R) ^ 2 := by positivity
      calc 101 * R / s / (y + 100 * R) ^ 2 = 101 * R / (s * (y + 100 * R) ^ 2) := by rw [div_div]
        _ ≤ 101 * R / ((95/100) * R * ((100999/1000) * R) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hK h7
        _ = (101 / ((95/100) * (100999/1000) ^ 2)) / R ^ 2 := by field_simp
        _ < ((2/100) * (9/10) ^ 2) / R ^ 2 := div_lt_div_of_pos_right (by norm_num) h8
        _ = (2/100) * ((9/10) / R) ^ 2 := by rw [div_pow]; ring
    linarith
  have : -(101 * R / s * (-1 / (y + 100 * R) ^ 2) - κ / s * (-p / E ^ 2)) / Q ^ 2 < (2/100) := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

theorem solution (κ c β a b ℓ u : ℝ) (T : ℕ) (hκ : 0 < κ) (hc : 0 ≤ c) (ha : 0 < a)
    (hab : a ≤ b) (hℓ : 0 < ℓ) (hℓJ : ℓ ≤ HZFixp.Main.recJ κ c β b)
    (hJu : HZFixp.Main.recJ κ c β a ≤ u) (hT₁ : 1 ≤ T)
    (hT : 20 * (u + |β|) ≤ (T : ℝ)) :
    ∀ A ∈ Set.Icc a b,
      HZFixp.Main.recF κ c β T T A = HZFixp.Main.recJ κ c β A ∧
      ∀ y ∈ Set.Icc (0.999 * (T : ℝ)) (1.001 * T),
        0.9 / (T : ℝ) < HZFixp.Main.recQ κ c β T y A ∧
        deriv (fun t => HZFixp.Main.recF κ c β T t A) y < -0.98 := by
  intro A ⟨hA₁, hA₂⟩
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT₁
  set R : ℝ := (T : ℝ) with hR
  clear_value R
  have hAc : 0 < A + c := by linarith
  have hJmono : ∀ x y : ℝ, 0 < x → x ≤ y → recJ κ c β y ≤ recJ κ c β x := by
    intro x y hx hxy
    unfold recJ
    have := div_le_div_of_nonneg_left hκ.le (by linarith : 0 < x + c) (by linarith : x + c ≤ y + c)
    linarith
  have hJb : recJ κ c β b ≤ recJ κ c β a := hJmono a b ha hab
  have hu : 0 < u := by linarith
  have hβ := abs_le.1 (show |β| ≤ R / 20 by linarith)
  have habs := abs_nonneg β
  set s := R + β with hs
  clear_value s
  have hs1 : (95/100) * R ≤ s := by linarith
  have hs2 : s ≤ (105/100) * R := by linarith
  have hs0 : 0 < s := by linarith
  -- v = κ/(A+c) with v + β ≤ u
  have hv : κ / (A + c) + β ≤ u := (hJmono a A ha hA₁).trans hJu
  refine ⟨?_, ?_⟩
  · unfold recF recQ recJ recD
    have hRne : R ≠ 0 := by positivity
    have h3 : 0 < κ + s * (A + c) := by positivity
    rw [← hs]
    have e1 : 101 * R / s / (R + 100 * R) = 1 / s := by field_simp; ring
    have e2 : (κ + s * c) / R * R + s * A = κ + s * (A + c) := by field_simp; ring
    rw [e1, e2]
    have e3 : 1 / s - κ / s / (κ + s * (A + c)) = (A + c) / (κ + s * (A + c)) := by
      field_simp; ring
    rw [e3]
    field_simp
    rw [hs]; ring
  intro y ⟨hy₁, hy₂⟩
  rw [show (0.9 : ℝ) = 9 / 10 by norm_num, show (-0.98 : ℝ) = -(98 / 100) by norm_num]
  rw [show (0.999 : ℝ) = 999 / 1000 by norm_num] at hy₁
  rw [show (1.001 : ℝ) = 1001 / 1000 by norm_num] at hy₂
  have hQ9 := recQ_lower κ c β u A R y hκ hc (by linarith) hT1 hT hv hy₁ hy₂ hu
  exact ⟨hQ9, recF_deriv_lt κ c β u A R y hκ hc (by linarith) hT1 hT hv hy₁ hy₂ hu hQ9⟩
