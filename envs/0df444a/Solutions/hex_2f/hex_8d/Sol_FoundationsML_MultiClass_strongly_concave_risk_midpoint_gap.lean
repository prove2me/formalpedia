-- Prove2me | solution 1 for FoundationsML.MultiClass.strongly_concave_risk_midpoint_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:48:55.481443+00:00
-- url     : https://prove2.me/submissions/37d76372-0226-4caa-b4b3-f51d62e3210a

import Mathlib

open Set

theorem solution (V : ℝ → ℝ) (c : ℝ) (hc : 0 < c) (hcont : ContinuousOn V (Icc 0 1))
    (hd : DifferentiableOn ℝ V (Ioo 0 1)) (hd2 : DifferentiableOn ℝ (deriv V) (Ioo 0 1))
    (h2 : ∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv V) x ≤ -c)
    (q q' : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) (hq' : q' ∈ Icc (0 : ℝ) 1) :
    c * (q - q') ^ 2 / 4 ≤ 2 * V ((q + q') / 2) - V q - V q' ∧
    (q - q') ^ 2 ≤ (2 / Real.sqrt c) ^ 2 * (2 * V ((q + q') / 2) - V q - V q') := by
  set g : ℝ → ℝ := fun x => V x + c / 2 * x ^ 2 with hg
  have hopen : IsOpen (Ioo (0 : ℝ) 1) := isOpen_Ioo
  have hdg : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (deriv V x + c * x) x := by
    intro x hx
    have h1 : HasDerivAt V (deriv V x) x :=
      ((hd x hx).differentiableAt (hopen.mem_nhds hx)).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => c / 2 * x ^ 2) (c / 2 * (2 * x ^ 1)) x :=
      (hasDerivAt_pow 2 x).const_mul (c / 2)
    exact (h1.add h2).congr_deriv (by ring)
  have hderivg : ∀ x ∈ Ioo (0 : ℝ) 1, deriv g x = deriv V x + c * x :=
    fun x hx => (hdg x hx).deriv
  have hEq : EqOn (deriv g) (fun x => deriv V x + c * x) (Ioo 0 1) := hderivg
  have hdd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv g) (deriv (deriv V) x + c) x := by
    intro x hx
    have h1 : HasDerivAt (deriv V) (deriv (deriv V) x) x :=
      ((hd2 x hx).differentiableAt (hopen.mem_nhds hx)).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => deriv V x + c * x) (deriv (deriv V) x + c * 1) x :=
      h1.add ((hasDerivAt_id x).const_mul c)
    rw [mul_one] at h2
    exact h2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) hEq)
  have hconc : ConcaveOn ℝ (Icc 0 1) g := by
    refine concaveOn_of_deriv2_nonpos (convex_Icc 0 1) ?_ ?_ ?_ ?_
    · exact hcont.add (continuous_const.mul (continuous_pow 2)).continuousOn
    · rw [interior_Icc]
      exact fun x hx => (hdg x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun x hx => (hdd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [Function.iterate_succ_apply, Function.iterate_one, (hdd x hx).deriv]
      linarith [h2 x hx]
  have hmid := hconc.2 hq hq' (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul, hg] at hmid
  have e1 : 1 / 2 * q + 1 / 2 * q' = (q + q') / 2 := by ring
  rw [e1] at hmid
  have hA : c * (q - q') ^ 2 / 4 ≤ 2 * V ((q + q') / 2) - V q - V q' := by
    nlinarith
  refine ⟨hA, ?_⟩
  have hs : (2 / Real.sqrt c) ^ 2 = 4 / c := by
    rw [div_pow, Real.sq_sqrt hc.le]; norm_num
  rw [hs]
  have : (q - q') ^ 2 = 4 / c * (c * (q - q') ^ 2 / 4) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left hA (by positivity)
