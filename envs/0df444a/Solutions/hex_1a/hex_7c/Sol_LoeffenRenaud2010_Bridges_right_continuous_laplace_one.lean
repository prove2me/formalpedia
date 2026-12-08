-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.right_continuous_laplace_one
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:50:02.884623+00:00
-- url     : https://prove2.me/submissions/99da77c8-227d-4967-96b3-f3cb3592a3f3

import Theorems.hex_20.hex_28.Thm_LoeffenRenaud2010_Bridges_right_continuous_positive_ae_zero
import Theorems.hex_a9.hex_ef.Thm_AvramDividend_Classical_avram_laplace_ae_zero_of_signed_20261026
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (R : ℝ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hR : ∀ x > 0, ContinuousWithinAt R (Ici x) x)
    (hLap : ∀ θ > b,
      IntegrableOn (fun x => Real.exp (-(θ*x))*R x) (Ioi 0) ∧
        (∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*R x)=1/θ) :
    ∀ x > 0, R x = 1 := by
  let T := fun x => R x-1
  have hh : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))), T x = 0 := by
    refine AvramDividend.Classical.avram_laplace_ae_zero_of_signed_20261026 T b (fun θ hθ => ?_)
    have hd : 0 < θ := hb.trans_lt hθ
    have he : IntegrableOn (fun x : ℝ => Real.exp (-(θ*x))) (Ioi 0) := by
      simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) 0
    have ht : (∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x)))=1/θ := by
      rw [show (fun x : ℝ => Real.exp (-(θ*x))) = fun x => Real.exp (-θ*x) by simp only [neg_mul]]
      simpa using integral_exp_mul_Ioi (neg_neg_of_pos hd) 0
    obtain ⟨hi,hj⟩ := hLap θ hθ
    simp only [T,mul_sub,mul_one]
    exact ⟨hi.sub he,by rw [integral_sub hi he,hj,ht,sub_self]⟩
  have hc : ∀ x > 0, ContinuousWithinAt T (Ici x) x :=
    fun x hx => (hR x hx).sub continuousWithinAt_const
  intro x hx
  exact sub_eq_zero.mp (LoeffenRenaud2010.Bridges.right_continuous_positive_ae_zero T hc hh x hx)
