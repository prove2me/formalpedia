-- Prove2me | solution 1 for FoundationsML.ModelSelection.standard_convex_surrogates_bound_zero_one_loss
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:36:38.018402+00:00
-- url     : https://prove2.me/submissions/f925da9a-db2f-422f-b91a-3f849a13471f

import Mathlib

theorem solution :
    (ConvexOn ℝ Set.univ (fun u : ℝ => max 0 (1 + u)) ∧ Monotone (fun u : ℝ => max 0 (1 + u)) ∧
      ∀ u : ℝ, (if u ≤ 0 then (1 : ℝ) else 0) ≤ max 0 (1 + -u)) ∧
    (ConvexOn ℝ Set.univ Real.exp ∧ Monotone Real.exp ∧
      ∀ u : ℝ, (if u ≤ 0 then (1 : ℝ) else 0) ≤ Real.exp (-u)) ∧
    (ConvexOn ℝ Set.univ (fun u : ℝ => Real.logb 2 (1 + Real.exp u)) ∧
      Monotone (fun u : ℝ => Real.logb 2 (1 + Real.exp u)) ∧
      ∀ u : ℝ, (if u ≤ 0 then (1 : ℝ) else 0) ≤ Real.logb 2 (1 + Real.exp (-u))) ∧
    (ConvexOn ℝ Set.univ (fun u : ℝ => (1 + u) ^ 2) ∧
      ∀ u : ℝ, (if u ≤ 0 then (1 : ℝ) else 0) ≤ (1 + -u) ^ 2) ∧
    (ConvexOn ℝ Set.univ (fun u : ℝ => (max 0 (1 + u)) ^ 2) ∧
      Monotone (fun u : ℝ => (max 0 (1 + u)) ^ 2) ∧
      ∀ u : ℝ, (if u ≤ 0 then (1 : ℝ) else 0) ≤ (max 0 (1 + -u)) ^ 2) := by
  -- hinge
  have hconv : ConvexOn ℝ Set.univ (fun u : ℝ => max 0 (1 + u)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have h1 : 0 ≤ a * max 0 (1 + x) + b * max 0 (1 + y) := by positivity
    have h2 : 1 + (a * x + b * y) ≤ a * max 0 (1 + x) + b * max 0 (1 + y) := by
      have := mul_le_mul_of_nonneg_left (le_max_right 0 (1 + x)) ha
      have := mul_le_mul_of_nonneg_left (le_max_right 0 (1 + y)) hb
      nlinarith
    exact max_le h1 h2
  have hmono : Monotone (fun u : ℝ => max 0 (1 + u)) := fun x y hxy =>
    max_le_max le_rfl (by linarith)
  have hnn : ∀ u : ℝ, 0 ≤ max 0 (1 + u) := fun u => le_max_left _ _
  -- exp
  have econv : ConvexOn ℝ Set.univ Real.exp := convexOn_exp
  -- logistic
  have gderiv : deriv (fun u : ℝ => Real.log (1 + Real.exp u)) =
      fun u => Real.exp u / (1 + Real.exp u) := by
    funext u
    exact (((Real.hasDerivAt_exp u).const_add 1).log (by positivity)).deriv
  have gdiff : Differentiable ℝ (fun u : ℝ => Real.log (1 + Real.exp u)) := fun u =>
    (((Real.hasDerivAt_exp u).const_add 1).log (by positivity)).differentiableAt
  have gconv : ConvexOn ℝ Set.univ (fun u : ℝ => Real.log (1 + Real.exp u)) := by
    refine Monotone.convexOn_univ_of_deriv gdiff ?_
    rw [gderiv]
    intro x y hxy
    have ex := Real.exp_pos x
    have hle := Real.exp_le_exp.mpr hxy
    simp only
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have lconv : ConvexOn ℝ Set.univ (fun u : ℝ => Real.logb 2 (1 + Real.exp u)) := by
    have hl2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos (by norm_num)).le
    have e : (fun u : ℝ => Real.logb 2 (1 + Real.exp u)) =
        fun u => (Real.log 2)⁻¹ • Real.log (1 + Real.exp u) := by
      funext u
      simp only [smul_eq_mul, Real.logb]
      ring
    rw [e]
    exact gconv.smul hl2
  have lmono : Monotone (fun u : ℝ => Real.logb 2 (1 + Real.exp u)) := fun x y hxy =>
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by linarith [Real.exp_le_exp.mpr hxy])
  -- square
  have sconv : ConvexOn ℝ Set.univ (fun u : ℝ => (1 + u) ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg ha hb, sq_nonneg (x - y), mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  -- squared hinge
  have qconv : ConvexOn ℝ Set.univ (fun u : ℝ => (max 0 (1 + u)) ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hc := hconv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hc
    set p := max 0 (1 + x)
    set q := max 0 (1 + y)
    have h0 : 0 ≤ max 0 (1 + (a * x + b * y)) := le_max_left _ _
    have hsq : (max 0 (1 + (a * x + b * y))) ^ 2 ≤ (a * p + b * q) ^ 2 :=
      pow_le_pow_left₀ h0 hc 2
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p - q))]
  refine ⟨⟨hconv, hmono, fun u => ?_⟩, ⟨econv, Real.exp_monotone, fun u => ?_⟩,
    ⟨lconv, lmono, fun u => ?_⟩, ⟨sconv, fun u => ?_⟩,
    ⟨qconv, fun x y hxy => pow_le_pow_left₀ (hnn x) (hmono hxy) 2, fun u => ?_⟩⟩
  · split_ifs with h
    · exact le_max_of_le_right (by linarith)
    · exact hnn _
  · split_ifs with h
    · exact Real.one_le_exp (by linarith)
    · exact (Real.exp_pos _).le
  · split_ifs with h
    · calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num)
            (by linarith [Real.one_le_exp (by linarith : (0:ℝ) ≤ -u)])
    · exact Real.logb_nonneg (by norm_num) (by linarith [Real.exp_pos (-u)])
  · split_ifs with h
    · nlinarith
    · positivity
  · split_ifs with h
    · rw [max_eq_right (by linarith)]
      nlinarith
    · positivity
