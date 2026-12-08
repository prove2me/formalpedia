-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.right_box_jump_commutation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T14:22:16.137513+00:00
-- url     : https://prove2.me/submissions/dec8190b-da09-4132-815f-18360bf2dda0

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal Interval
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [SFinite μ] (v : ℝ → ℝ)
    (hvI : ∀ a b, IntervalIntegrable v volume a b)
    (e : ℝ) (he : 0 < e) (x : ℝ)
    (hD : IntervalIntegrable (deriv v) volume (x+e) (x+2*e))
    (hJ : Integrable (fun p : ℝ × ℝ =>
      SpectrallyNegativeLevy.generatorIntegrand v (x+p.1) p.2)
      ((volume.restrict (Ioc e (2*e))).prod μ)) :
    let B := fun z => (∫ t in (z+e)..(z+2*e), v t)/e
    deriv B x = (∫ t in (x+e)..(x+2*e), deriv v t)/e →
    Integrable (SpectrallyNegativeLevy.generatorIntegrand B x) μ ∧
      (∫ y, SpectrallyNegativeLevy.generatorIntegrand B x y ∂μ) =
        (∫ t in e..(2*e), (∫ y, SpectrallyNegativeLevy.generatorIntegrand v (x+t) y ∂μ))/e := by
  let B := fun z => (∫ t in (z+e)..(z+2*e), v t)/e
  let H := SpectrallyNegativeLevy.generatorIntegrand v
  let I := Ioc e (2*e)
  let m := (volume : Measure ℝ).restrict I
  change deriv B x = _ → _
  intro hB'
  have he2 : e ≤ 2*e := by linarith
  have int_shift (f : ℝ → ℝ) (z : ℝ) :
      (∫ t, f (z+t) ∂m) = ∫ t in (z+e)..(z+2*e), f t := by
    change (∫ t in Ioc e (2*e), f (z+t)) = _
    rw [← intervalIntegral.integral_of_le he2,intervalIntegral.integral_comp_add_left]
  have hi (z : ℝ) : Integrable (fun t => v (z+t)) m := by
    change IntegrableOn (fun t => v (z+t)) (Ioc e (2*e)) volume
    simpa only [add_sub_cancel_left] using ((hvI (z+e) (z+2*e)).comp_add_left z).1
  have hd : Integrable (fun t => deriv v (x+t)) m := by
    change IntegrableOn (fun t => deriv v (x+t)) (Ioc e (2*e)) volume
    simpa only [add_sub_cancel_left] using (hD.comp_add_left x).1
  have hK (y : ℝ) : SpectrallyNegativeLevy.generatorIntegrand B x y =
      (∫ t, H (x+t) y ∂m)/e := by
    let c := y * (Ioo (-1 : ℝ) 1).indicator 1 y
    have Hs :
        (fun t => H (x+t) y) = fun t => v ((x+y)+t)-v (x+t)-c*deriv v (x+t) := by
      funext t
      simp only [H,SpectrallyNegativeLevy.generatorIntegrand,c]
      rw [show x+t+y=x+y+t by ring]
      ring
    rw [Hs]
    have h₁ := integral_sub (f := fun t => v (x+y+t)-v (x+t))
      (g := fun t => c*deriv v (x+t)) ((hi (x+y)).sub (hi x)) (hd.const_mul c)
    have h₂ := integral_sub (f := fun t => v (x+y+t)) (g := fun t => v (x+t)) (hi (x+y)) (hi x)
    rw [h₁,h₂,integral_const_mul,
      int_shift v (x+y),int_shift v x,int_shift (deriv v) x]
    unfold SpectrallyNegativeLevy.generatorIntegrand
    rw [hB']
    dsimp [B,c]
    ring
  have hjS : Integrable (fun p : ℝ × ℝ => H (x+p.2) p.1) (μ.prod m) :=
    hJ.swap
  have hjI : Integrable (fun y => ∫ t, H (x+t) y ∂m) μ := hjS.integral_prod_left
  constructor
  · have Hf : SpectrallyNegativeLevy.generatorIntegrand B x =
        fun y => (∫ t, H (x+t) y ∂m)/e := funext hK
    rw [Hf]
    exact hjI.div_const _
  · change (∫ y, SpectrallyNegativeLevy.generatorIntegrand B x y ∂μ) = _
    simp_rw [hK]
    rw [integral_div,
      integral_integral_swap (f := fun y t => H (x+t) y) hjS]
    rw [intervalIntegral.integral_of_le he2]
