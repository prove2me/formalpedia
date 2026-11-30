-- Prove2me | solution 1 for Kyprianou.Ch05.passageWeightedTailLaplaceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:40:54.203602+00:00
-- url     : https://prove2.me/submissions/ec5243a5-4635-4e38-a124-f1856693c42f

import Mathlib
import Theorems.hex_b6.hex_5d.Thm_Kyprianou_Ch05_passageExponentialPrimitiveV1
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem solution
    (mu : Measure ℝ) (beta q : ℝ) (hb : 0 ≤ beta) (hbq : beta < q)
    (hs : mu (Iio 0) = 0)
    (hi : Integrable (fun z : ℝ => Real.exp (-beta*z)) mu)
    (hq : Integrable (fun z : ℝ => Real.exp (-q*z)) mu) :
    (∫ x in Ioi (0 : ℝ), Real.exp ((beta-q)*x) *
      (∫ z in Ioi x, Real.exp (-beta*z) ∂mu) ∂volume) =
      ((∫ z, Real.exp (-beta*z) ∂mu) -
        (∫ z, Real.exp (-q*z) ∂mu)) / (q-beta) := by
  classical
  let m : Measure ℝ := mu.withDensity (fun z => ENNReal.ofReal (Real.exp (-beta*z)))
  have hm : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (-beta*z))) := by fun_prop
  haveI : IsFiniteMeasure m := ⟨by
    dsimp [m]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => Real.exp_nonneg (-beta*z))).mp hi.hasFiniteIntegral⟩
  let v : Measure ℝ := volume.restrict (Ioi 0)
  let f : ℝ × ℝ → ℝ := fun p => if p.1 < p.2 then Real.exp ((beta-q)*p.1) else 0
  have hf : Measurable f := Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    (by fun_prop) measurable_const
  have he : Integrable (fun x : ℝ => Real.exp ((beta-q)*x)) v :=
    integrableOn_exp_mul_Ioi (sub_neg.mpr hbq) 0
  have hprod := he.mul_prod (integrable_const (1 : ℝ) (μ := m))
  have hfi : Integrable f (v.prod m) := by
    refine hprod.mono' hf.aestronglyMeasurable ?_
    filter_upwards with p
    dsimp [f]
    by_cases hp : p.1 < p.2 <;> simp [hp, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] <;> positivity
  have hx (x : ℝ) : (∫ z, f (x,z) ∂m) =
      Real.exp ((beta-q)*x) * (∫ z in Ioi x, Real.exp (-beta*z) ∂mu) := by
    rw [← integral_const_mul]
    dsimp [m]
    rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : x < z <;>
      simp [f, hz, Set.indicator_apply, ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_comm]
  have hz (z : ℝ) (hz : 0 ≤ z) : (∫ x, f (x,z) ∂v) =
      (1 - Real.exp ((beta-q)*z)) / (q-beta) := by
    change (∫ x, (Iio z).indicator (fun x => Real.exp ((beta-q)*x)) x ∂v) = _
    rw [integral_indicator measurableSet_Iio]
    dsimp [v]
    rw [Measure.restrict_restrict measurableSet_Iio]
    rw [show Iio z ∩ Ioi (0 : ℝ) = Ioo 0 z by ext x; simp [and_comm],
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz]
    exact passageExponentialPrimitiveV1 q beta z (ne_of_gt hbq)
  calc
    _ = ∫ x, ∫ z, f (x,z) ∂m ∂v := by simp_rw [hx]; rfl
    _ = ∫ z, ∫ x, f (x,z) ∂v ∂m := integral_integral_swap hfi
    _ = ∫ z, (1 - Real.exp ((beta-q)*z)) / (q-beta) ∂m := by
      apply integral_congr_ae
      have hnon : ∀ᵐ z ∂mu, 0 ≤ z := by
        rw [ae_iff]
        rw [show {z : ℝ | ¬ 0 ≤ z} = Iio 0 by ext z; simp [not_le]]
        exact hs
      filter_upwards [(withDensity_absolutelyContinuous mu _).ae_le hnon] with z h
      exact hz z h
    _ = _ := by
      dsimp [m]
      rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have heq : (fun z : ℝ => (ENNReal.ofReal (Real.exp (-beta*z))).toReal •
          ((1 - Real.exp ((beta-q)*z)) / (q-beta))) =
          fun z => (Real.exp (-beta*z) - Real.exp (-q*z)) / (q-beta) := by
        funext z
        rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, ← mul_div_assoc,
          mul_sub, mul_one, ← Real.exp_add]
        rw [show -beta*z + (beta-q)*z = -q*z by ring]
      rw [heq, integral_div, integral_sub hi hq]
