-- Prove2me | solution 1 for MoneyBurningTrade.IndependentSurplus.Supplement.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T15:09:25.467065+00:00
-- url     : https://prove2.me/submissions/e1a8e6ff-ce69-4431-b324-cd15a7ea2c7f

import Mathlib
import Definitions.hex_6e.hex_2e.Def_MoneyBurningTrade_IndependentSurplus_Supplement_ExponentialLaws
import Definitions.hex_f3.hex_71.Def_SecondBestBT_firstBest

set_option autoImplicit false
open MeasureTheory MoneyBurningTrade.IndependentSurplus.Supplement

lemma inner_int (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ b in (0:ℝ)..t, Real.exp (-b) * max (b - s) 0 = Real.exp (-s) - (t - s + 1) * Real.exp (-t) := by
  have hc : Continuous (fun b : ℝ => Real.exp (-b) * max (b - s) 0) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := s) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h1 : ∫ b in (0:ℝ)..s, Real.exp (-b) * max (b - s) 0 = 0 := by
    have : ∫ b in (0:ℝ)..s, Real.exp (-b) * max (b - s) 0 = ∫ b in (0:ℝ)..s, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro b hb
      rw [Set.uIcc_of_le hs] at hb
      simp only
      rw [max_eq_right (by linarith [hb.2])]; ring
    rw [this, intervalIntegral.integral_zero]
  have h2 : ∫ b in s..t, Real.exp (-b) * max (b - s) 0 = ∫ b in s..t, Real.exp (-b) * (b - s) := by
    apply intervalIntegral.integral_congr
    intro b hb
    rw [Set.uIcc_of_le hst] at hb
    simp only
    rw [max_eq_left (by linarith [hb.1])]
  rw [h1, h2, zero_add]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun b => -(b - s + 1) * Real.exp (-b))]
  · ring
  · intro b _
    have h : HasDerivAt (fun b => -(b - s + 1) * Real.exp (-b))
        (-1 * Real.exp (-b) + (-(b - s + 1)) * (Real.exp (-b) * -1)) b :=
      ((((hasDerivAt_id' b).sub_const s).add_const 1).neg).mul ((hasDerivAt_neg' b).exp)
    exact h.congr_deriv (by ring)
  · exact (by fun_prop : Continuous (fun b : ℝ => Real.exp (-b) * (b - s))).intervalIntegrable _ _

theorem solution (t : ℝ) (ht : 4 ≤ t) :
    SecondBestBT.firstBest (bdSellerLaw t) (bdBuyerLaw t) =
      bdLambda t ^ 2 * ((t - 2) * Real.exp (-t) + (t + 2) * Real.exp (-2 * t)) ∧
    bdLambda t ^ 2 * t * Real.exp (-t) / 2 ≤
      bdLambda t ^ 2 * ((t - 2) * Real.exp (-t) + (t + 2) * Real.exp (-2 * t)) := by
  set L := bdLambda t with hL
  have he1 : Real.exp (-t) < 1 := by have := Real.exp_lt_exp.2 (show -t < 0 by linarith); simpa using this
  have hL0 : 0 < L := by rw [hL]; unfold bdLambda; apply div_pos one_pos; linarith
  have hE : 0 < Real.exp (-t) := Real.exp_pos _
  constructor
  · unfold SecondBestBT.firstBest bdSellerLaw bdBuyerLaw
    rw [prod_withDensity (by fun_prop) (by fun_prop), Measure.prod_restrict,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Filter.Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
    have hG : ∀ p : ℝ × ℝ, (ENNReal.ofReal (bdLambda t * Real.exp (p.1 - t)) *
        ENNReal.ofReal (bdLambda t * Real.exp (-p.2))).toReal • max (p.2 - p.1) 0 =
        L ^ 2 * Real.exp (-t) * (Real.exp p.1 * (Real.exp (-p.2) * max (p.2 - p.1) 0)) := by
      intro p
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
        smul_eq_mul, ← hL]
      simp only [Real.exp_neg, Real.exp_sub]
      field_simp
    simp_rw [hG]
    rw [setIntegral_prod _ ((by fun_prop : Continuous (fun p : ℝ × ℝ => L ^ 2 * Real.exp (-t) *
        (Real.exp p.1 * (Real.exp (-p.2) * max (p.2 - p.1) 0)))).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc))]
    have hin : ∀ s ∈ Set.Icc (0:ℝ) t, ∫ b in Set.Icc (0:ℝ) t, L ^ 2 * Real.exp (-t) *
        (Real.exp s * (Real.exp (-b) * max (b - s) 0)) =
        L ^ 2 * Real.exp (-t) * (1 - (t - s + 1) * Real.exp (s - t)) := by
      intro s hs
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        inner_int s t hs.1 hs.2]
      congr 1
      rw [mul_sub, ← Real.exp_add, Real.exp_sub]; simp [Real.exp_neg]; ring
    rw [setIntegral_congr_fun measurableSet_Icc hin]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => s - (t - s + 2) * Real.exp (s - t))]
    · have : Real.exp (0 - t) = Real.exp (-t) := by ring_nf
      simp only [sub_self, Real.exp_zero, this]
      have e2 : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by rw [← Real.exp_add]; ring_nf
      rw [e2]; ring
    · intro s _
      have h : HasDerivAt (fun s => s - (t - s + 2) * Real.exp (s - t))
          (1 - (-1 * Real.exp (s - t) + (t - s + 2) * (Real.exp (s - t) * 1))) s :=
        (hasDerivAt_id' s).sub ((((hasDerivAt_id' s).const_sub t).add_const 2).mul
          (((hasDerivAt_id' s).sub_const t).exp))
      exact h.congr_deriv (by ring)
    · exact (by fun_prop : Continuous (fun s : ℝ => 1 - (t - s + 1) * Real.exp (s - t))).intervalIntegrable _ _
  · have : 0 ≤ (t + 2) * Real.exp (-2 * t) := by positivity
    have h2 : t * Real.exp (-t) / 2 ≤ (t - 2) * Real.exp (-t) := by nlinarith
    have hL2 : 0 < L ^ 2 := by positivity
    nlinarith
