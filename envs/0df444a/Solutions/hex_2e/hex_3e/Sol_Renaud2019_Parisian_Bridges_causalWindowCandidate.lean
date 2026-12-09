-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.causalWindowCandidate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:51:32.6594+00:00
-- url     : https://prove2.me/submissions/dd1b3ae2-00c3-4e6a-aef4-03016f3ab3d1

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

theorem solution (Z W : ℝ → ℝ) (p θ a : ℝ) (ha : 0 ≤ a) (hZa : Z a ≠ 0)
    (hW : ∀ t < 0, W t = 0)
    (hV : ∀ x ≥ 0, Z x + p * (∫ y in Ioc (0 : ℝ) x, W y * Z (x-y)) = Real.exp (θ*x))
    (hNeg : ∀ x < 0, Z x = Real.exp (θ*x))
    (hi : ∀ x ≤ a, IntegrableOn (fun y => W (x-y)*Z y) (Icc 0 a)) :
    ∀ x ≤ a, Z x / Z a = Real.exp (-θ*(a-x)) +
      p * (∫ y in Icc (0 : ℝ) a, (Real.exp (-θ*(a-x))*W (a-y) - W (x-y)) * (Z y / Z a)) := by
  intro x hx
  let C (z : ℝ) := ∫ y in Icc (0 : ℝ) a, W (z-y)*Z y
  have hC (z : ℝ) (hz : z ≤ a) : Z z + p*C z = Real.exp (θ*z) := by
    by_cases hz₀ : 0 ≤ z
    · have hia : IntervalIntegrable (fun y => W (z-y)*Z y) volume 0 a :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).2
          ((hi z hz).mono_set Ioc_subset_Icc_self)
      have hlo := hia.mono_set (show uIcc (0 : ℝ) z ⊆ uIcc 0 a by
        rw [uIcc_of_le hz₀, uIcc_of_le ha]; exact Icc_subset_Icc_right hz)
      have hhi := hia.mono_set (show uIcc z a ⊆ uIcc 0 a by
        rw [uIcc_of_le hz, uIcc_of_le ha]; exact Icc_subset_Icc_left hz₀)
      have hz0 : (∫ y in z..a, W (z-y)*Z y) = 0 := by
        rw [intervalIntegral.integral_of_le hz]
        exact setIntegral_eq_zero_of_forall_eq_zero (fun y hy => by
          rw [hW (z-y) (sub_neg.mpr hy.1), zero_mul])
      have hflip : (∫ y in (0 : ℝ)..z, W (z-y)*Z y) =
          ∫ y in Ioc (0 : ℝ) z, W y*Z (z-y) := by
        have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := z)
          (fun y => W y*Z (z-y)) z
        simp only [sub_sub_cancel, sub_self, sub_zero, intervalIntegral.integral_of_le hz₀] at h ⊢
        exact h
      dsimp only [C]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
        ← intervalIntegral.integral_add_adjacent_intervals hlo hhi, hz0, add_zero, hflip]
      exact hV z hz₀
    · have hzn : z < 0 := lt_of_not_ge hz₀
      have hz0 : C z = 0 := by
        unfold C
        exact setIntegral_eq_zero_of_forall_eq_zero (fun y hy => by
          rw [hW (z-y) (sub_neg.mpr (hzn.trans_le hy.1)), zero_mul])
      rw [hz0, mul_zero, add_zero, hNeg z hzn]
  let e := Real.exp (-θ*(a-x))
  have hi' : (∫ y in Icc (0 : ℝ) a, (e*W (a-y)-W (x-y))*(Z y/Z a))
      = (e*C a-C x)/Z a := by
    have hu : (fun y => (e*W (a-y)-W (x-y))*(Z y/Z a)) =
        fun y => (e*(W (a-y)*Z y)-W (x-y)*Z y) * (Z a)⁻¹ := by
      funext y
      simp only [div_eq_mul_inv]
      ring
    rw [hu, integral_mul_const, integral_sub ((hi a le_rfl).const_mul e) (hi x hx),
      integral_const_mul, div_eq_mul_inv]
  change Z x / Z a = e + p * _
  rw [hi']
  have he : e * Real.exp (θ*a) = Real.exp (θ*x) := by
    unfold e
    rw [← Real.exp_add]
    congr 1
    ring
  field_simp [hZa]
  calc
    Z x = Real.exp (θ*x)-p*C x := by linarith [hC x hx]
    _ = e * Real.exp (θ*a)-p*C x := by rw [he]
    _ = e*(Z a+p*C a)-p*C x := by rw [hC a le_rfl]
    _ = _ := by ring
