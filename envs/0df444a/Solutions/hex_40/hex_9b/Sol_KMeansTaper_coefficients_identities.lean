-- Prove2me | solution 1 for KMeansTaper.coefficients_identities
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:54:22.122809+00:00
-- url     : https://prove2.me/submissions/7dbec0bf-c1aa-43c6-8c8b-61f00d64cf93

import Mathlib
import Definitions.hex_05.hex_2d.Def_KMeansTaper_coefP

section
namespace KMeansTaper.Dev.Coef

open intervalIntegral MeasureTheory

noncomputable def Q (n : ℕ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, t ^ n * Real.exp (-(t * x))

lemma Q_cont_int (n : ℕ) (x : ℝ) :
    IntervalIntegrable (fun t : ℝ => t ^ n * Real.exp (-(t * x))) volume 0 1 := by
  apply Continuous.intervalIntegrable
  fun_prop

lemma hasDerivAt_Q (n : ℕ) (x₀ : ℝ) : HasDerivAt (Q n) (-(Q (n + 1) x₀)) x₀ := by
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1)
    (F := fun (x t : ℝ) => t ^ n * Real.exp (-(t * x)))
    (F' := fun (x t : ℝ) => -(t ^ (n + 1) * Real.exp (-(t * x))))
    (x₀ := x₀) (s := Metric.ball x₀ 1) (bound := fun _ => Real.exp (|x₀| + 1))
    (Metric.ball_mem_nhds x₀ one_pos)
    (Filter.Eventually.of_forall fun x => by
      exact (Continuous.aestronglyMeasurable (by fun_prop)))
    (Q_cont_int n x₀)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (by
      refine Filter.Eventually.of_forall fun t ht x hx => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      obtain ⟨ht0, ht1⟩ := ht
      have hx' : |x| ≤ |x₀| + 1 := by
        have := abs_sub_abs_le_abs_sub x x₀
        rw [Metric.mem_ball, Real.dist_eq] at hx
        linarith
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      have h1 : t ^ (n + 1) ≤ 1 := pow_le_one₀ ht0.le ht1
      have h2 : Real.exp (-(t * x)) ≤ Real.exp (|x₀| + 1) := by
        apply Real.exp_le_exp.mpr
        have : -(t * x) ≤ |t * x| := neg_le_abs _
        rw [abs_mul, abs_of_pos ht0] at this
        have : t * |x| ≤ |x| := by nlinarith [abs_nonneg x]
        linarith
      calc t ^ (n + 1) * Real.exp (-(t * x)) ≤ 1 * Real.exp (|x₀| + 1) := by
            apply mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
        _ = _ := one_mul _)
    intervalIntegrable_const
    (by
      refine Filter.Eventually.of_forall fun t ht x _ => ?_
      have h : HasDerivAt (fun y : ℝ => -(t * y)) (-t) x := by
        exact (((hasDerivAt_id x).const_mul t).neg).congr_deriv (by simp)
      have h2 := (h.exp).const_mul (t ^ n)
      exact h2.congr_deriv (by ring))
  have h := key.2
  rw [intervalIntegral.integral_neg] at h
  exact h

lemma Q_nonneg (n : ℕ) {x : ℝ} : 0 ≤ Q n x := by
  unfold Q
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  have := ht.1
  positivity

lemma Q_pos (n : ℕ) (x : ℝ) : 0 < Q n x := by
  unfold Q
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (Q_cont_int n x)
  · intro t ht
    have := ht.1
    have := Real.exp_pos (-(t * x))
    positivity
  · exact one_pos

lemma Q_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : Q n x ≤ 1 / (n + 1) := by
  unfold Q
  have : ∫ t in (0 : ℝ)..1, t ^ n = 1 / (n + 1) := by
    simp [integral_pow]
  rw [← this]
  apply intervalIntegral.integral_mono_on zero_le_one (Q_cont_int n x)
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro t ht
  have h0 := ht.1
  have : Real.exp (-(t * x)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  calc t ^ n * Real.exp (-(t * x)) ≤ t ^ n * 1 := by
        apply mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := mul_one _

lemma Q_succ_le (n : ℕ) (x : ℝ) : Q (n + 1) x ≤ Q n x := by
  unfold Q
  apply intervalIntegral.integral_mono_on zero_le_one (Q_cont_int _ x) (Q_cont_int _ x)
  intro t ht
  have h0 := ht.1
  have h1 := ht.2
  have : t ^ (n + 1) ≤ t ^ n := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) h1
  exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le

lemma Q_anti_one (n : ℕ) {x : ℝ} (hx : x ≤ 1) : Q n 1 ≤ Q n x := by
  unfold Q
  apply intervalIntegral.integral_mono_on zero_le_one (Q_cont_int _ _) (Q_cont_int _ _)
  intro t ht
  have h0 := ht.1
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith

/-- integration by parts -/
lemma ibp (x : ℝ) (g g' : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') (hgc : Continuous g) :
    ∫ t in (0 : ℝ)..1, (g' t - x * g t) * Real.exp (-(t * x)) = g 1 * Real.exp (-x) - g 0 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => g t * Real.exp (-(t * x))) ((g' t - x * g t) * Real.exp (-(t * x))) t := by
    intro t _
    have h : HasDerivAt (fun y : ℝ => -(y * x)) (-x) t := by
      exact (((hasDerivAt_id t).mul_const x).neg).congr_deriv (by simp)
    have h2 := (hg t).mul h.exp
    exact h2.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable
    have := hgc; have := hg'
    fun_prop)]
  simp

lemma R0 (x : ℝ) : x * Q 0 x = 1 - Real.exp (-x) := by
  have h := ibp x (fun _ => 1) (fun _ => 0) (fun t => hasDerivAt_const t 1) continuous_const continuous_const
  have e : ∫ t in (0 : ℝ)..1, ((fun _ : ℝ => (0:ℝ)) t - x * (fun _ : ℝ => (1:ℝ)) t) * Real.exp (-(t * x))
      = -(x * Q 0 x) := by
    have : ∀ t : ℝ, ((fun _ : ℝ => (0:ℝ)) t - x * (fun _ : ℝ => (1:ℝ)) t) * Real.exp (-(t * x))
        = -x * (t ^ 0 * Real.exp (-(t * x))) := by intro t; simp
    simp only [this]
    rw [intervalIntegral.integral_const_mul]
    simp [Q]
  rw [e] at h
  simp at h
  linarith

lemma R1 (x : ℝ) : Real.exp (-x) = Q 0 x - x * Q 1 x := by
  have h := ibp x (fun t => t) (fun _ => 1) (fun t => hasDerivAt_id' t) continuous_const continuous_id
  have e : ∫ t in (0 : ℝ)..1, ((fun _ : ℝ => (1:ℝ)) t - x * (fun t : ℝ => t) t) * Real.exp (-(t * x))
      = Q 0 x - x * Q 1 x := by
    have : ∀ t : ℝ, ((fun _ : ℝ => (1:ℝ)) t - x * (fun t : ℝ => t) t) * Real.exp (-(t * x))
        = t ^ 0 * Real.exp (-(t * x)) - x * (t ^ 1 * Real.exp (-(t * x))) := by intro t; simp; ring
    simp only [this]
    rw [intervalIntegral.integral_sub (Q_cont_int 0 x) ((Q_cont_int 1 x).const_mul x),
      intervalIntegral.integral_const_mul]
    rfl
  rw [e] at h
  simpa using h.symm

lemma R2 (x : ℝ) : Real.exp (-x) = 2 * Q 1 x - x * Q 2 x := by
  have h := ibp x (fun t => t ^ 2) (fun t => 2 * t) (fun t => by simpa using hasDerivAt_pow 2 t)
    (by fun_prop) (by fun_prop)
  have e : ∫ t in (0 : ℝ)..1, ((fun t : ℝ => 2 * t) t - x * (fun t : ℝ => t ^ 2) t) * Real.exp (-(t * x))
      = 2 * Q 1 x - x * Q 2 x := by
    have : ∀ t : ℝ, ((fun t : ℝ => 2 * t) t - x * (fun t : ℝ => t ^ 2) t) * Real.exp (-(t * x))
        = 2 * (t ^ 1 * Real.exp (-(t * x))) - x * (t ^ 2 * Real.exp (-(t * x))) := by intro t; simp; ring
    simp only [this]
    rw [intervalIntegral.integral_sub ((Q_cont_int 1 x).const_mul 2) ((Q_cont_int 2 x).const_mul x),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  rw [e] at h
  simpa using h.symm

lemma m_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - Q 0 x - x * Q 1 x := by
  have h1 : 1 - Q 0 x = ∫ t in (0 : ℝ)..1, (1 - t ^ 0 * Real.exp (-(t * x))) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (Q_cont_int 0 x)]
    simp [Q]
  have h2 : x * Q 1 x = ∫ t in (0 : ℝ)..1, x * (t ^ 1 * Real.exp (-(t * x))) := by
    rw [intervalIntegral.integral_const_mul]; rfl
  have : x * Q 1 x ≤ 1 - Q 0 x := by
    rw [h1, h2]
    apply intervalIntegral.integral_mono_on zero_le_one ((Q_cont_int 1 x).const_mul x)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro t ht
    have h0 := ht.1
    have hu : 0 ≤ t * x := mul_nonneg h0 hx
    have := Real.add_one_le_exp (t * x)
    have e : Real.exp (-(t * x)) * Real.exp (t * x) = 1 := by rw [← Real.exp_add]; simp
    have hp := Real.exp_pos (-(t * x))
    simp only [pow_zero, pow_one, one_mul]
    nlinarith
  linarith

lemma coefP_eq (x : ℝ) : coefP x = Q 1 x := by
  simp [coefP, Q]

lemma coefA_eq (κ x : ℝ) : coefA κ x = 1 + κ * (1 - Q 0 x) := by
  unfold coefA
  congr 2
  rw [intervalIntegral.integral_sub intervalIntegrable_const (by simpa using Q_cont_int 0 x)]
  simp [Q]

lemma deriv_coefA (κ : ℝ) : deriv (coefA κ) = fun x => κ * Q 1 x := by
  funext x
  have : coefA κ = fun x => 1 + κ * (1 - Q 0 x) := funext (coefA_eq κ)
  rw [this]
  have h := ((hasDerivAt_Q 0 x).const_sub 1).const_mul κ |>.const_add 1
  rw [h.deriv]
  simp

lemma deriv_coefB (κ : ℝ) : deriv (coefB κ) = fun x => -(κ * Q 2 x) := by
  funext x
  have : coefB κ = fun x => κ * Q 1 x := by funext x; simp [coefB, coefP_eq]
  rw [this]
  rw [((hasDerivAt_Q 1 x).const_mul κ).deriv]
  simp

lemma deriv_deriv_coefB (κ : ℝ) : deriv (deriv (coefB κ)) = fun x => κ * Q 3 x := by
  funext x
  rw [deriv_coefB]
  exact (((hasDerivAt_Q 2 x).const_mul κ).neg.deriv).trans (by simp)

lemma deriv_deriv_coefA (κ : ℝ) : deriv (deriv (coefA κ)) = fun x => -(κ * Q 2 x) := by
  funext x
  rw [deriv_coefA]
  rw [((hasDerivAt_Q 1 x).const_mul κ).deriv]
  simp

end KMeansTaper.Dev.Coef

namespace KMeansTaper

open Dev.Coef in
theorem chk_coefficients_identities (κ : ℝ) (hκ : 0 < κ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    deriv (coefA κ) x = coefB κ x ∧
    deriv (deriv (coefA κ)) x < 0 ∧
    0 ≤ coefM κ x ∧
    (0 < κ * coefP 1 ∧ κ * coefP 1 ≤ coefB κ x ∧ coefB κ x ≤ κ / 2) ∧
    |deriv (coefB κ) x| ≤ κ / 3 ∧
    |deriv (deriv (coefB κ)) x| ≤ κ / 4 ∧
    coefA κ 1 = 1 + κ / Real.exp 1 ∧
    (1 + x) * coefA κ x + x * coefB κ x - 1 = (1 + κ) * x ∧
    coefA κ x + (2 + x) * coefB κ x + x * deriv (coefB κ) x = 1 + κ ∧
    (∀ y : ℝ, (1 + y) * (coefA κ x + coefB κ x * (y - x)) + y * coefB κ x
        + x * (y - x) * deriv (coefB κ) x - 1 = (1 + κ) * y + coefB κ x * (y - x) ^ 2) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1,
        1 ≤ coefA κ x + coefB κ x * (y - x) ∧ coefA κ x + coefB κ x * (y - x) ≤ 1 + κ) := by
  have hB : ∀ z, coefB κ z = κ * Q 1 z := fun z => by simp [coefB, coefP_eq]
  have hA := coefA_eq κ
  have hM : coefM κ x = κ * (1 - Q 0 x - x * Q 1 x) := by
    unfold coefM; rw [hA, hB]; ring
  have hD := congrFun (deriv_coefB κ) x
  have e0 := R0 x
  have e1 := R1 x
  have e2 := R2 x
  have Q1nn := Q_nonneg 1 (x := x)
  have Q2nn := Q_nonneg 2 (x := x)
  have Q1le := Q_le 1 hx0
  have Q2le := Q_le 2 hx0
  have Q3le := Q_le 3 hx0
  have Q3nn := Q_nonneg 3 (x := x)
  have Q21 : Q 2 x ≤ Q 1 x := Q_succ_le 1 x
  have I1 : (1 + x) * coefA κ x + x * coefB κ x - 1 = (1 + κ) * x := by
    rw [hA, hB]; nlinarith [e0, e1]
  have I2 : coefA κ x + (2 + x) * coefB κ x + x * deriv (coefB κ) x = 1 + κ := by
    rw [hA, hB, hD]; nlinarith [e1, e2]
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, I1, I2, ?_, ?_⟩
  · rw [congrFun (deriv_coefA κ) x, hB]
  · rw [congrFun (deriv_deriv_coefA κ) x]
    have := Q_pos 2 x
    nlinarith
  · rw [hM]
    exact mul_nonneg hκ.le (m_nonneg hx0)
  · rw [coefP_eq]
    exact mul_pos hκ (Q_pos 1 1)
  · rw [coefP_eq, hB]
    exact mul_le_mul_of_nonneg_left (Q_anti_one 1 hx1) hκ.le
  · rw [hB]; norm_num at Q1le; nlinarith
  · rw [hD, abs_neg, abs_of_nonneg (by positivity)]
    norm_num at Q2le; nlinarith
  · rw [congrFun (deriv_deriv_coefB κ) x, abs_of_nonneg (by positivity)]
    norm_num at Q3le; nlinarith
  · rw [hA]
    have : Q 0 1 = 1 - Real.exp (-1) := by have := R0 1; linarith
    rw [this, Real.exp_neg]; field_simp; ring
  · intro y; linear_combination I1 + (y - x) * I2
  · intro y hy
    obtain ⟨hy0, hy1⟩ := hy
    have hBx := hB x
    have hAm : coefA κ x = 1 + coefM κ x + x * coefB κ x := by unfold coefM; ring
    have hmn : 0 ≤ coefM κ x := by rw [hM]; exact mul_nonneg hκ.le (m_nonneg hx0)
    have hBn : 0 ≤ coefB κ x := by rw [hBx]; positivity
    constructor
    · rw [hAm]; nlinarith [mul_nonneg hBn hy0]
    · have hA2 : coefA κ x = 1 + κ - (2 + x) * coefB κ x - x * deriv (coefB κ) x := by linarith
      rw [hA2, hD, hBx]
      nlinarith [mul_nonneg hκ.le Q1nn, mul_nonneg (mul_nonneg hκ.le hx0) (sub_nonneg.2 Q21),
        mul_nonneg (mul_nonneg hκ.le Q1nn) (sub_nonneg.2 hy1)]

end KMeansTaper
end

theorem solution : type_of% @KMeansTaper.chk_coefficients_identities := @KMeansTaper.chk_coefficients_identities
