-- Prove2me | solution 1 for Kyprianou.Ch05.laplaceCumulativeRatioLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:00:48.163897+00:00
-- url     : https://prove2.me/submissions/1bf44308-4659-4e21-aaa6-08f416d5300c

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Apply filter dominated convergence and evaluate the Gamma integral. -/
theorem solution
    (F : Real → Real) (rho : Real) (l : Filter Real) [l.IsCountablyGenerated]
    (hF : Measurable F) (hrho : 0 ≤ rho)
    (hRatio : ∀ y : Real, 0 < y →
      Tendsto (fun x => F (x*y)/F x) l (nhds (y^rho)))
    (B : Real → Real) (hB : IntegrableOn B (Ioi 0))
    (hBound : ∀ᶠ x in l, ∀ᵐ y ∂volume.restrict (Ioi 0),
      ‖Real.exp (-y)*(F (x*y)/F x)‖ ≤ B y) :
    Tendsto (fun x => ∫ y in Ioi (0 : Real),
      Real.exp (-y)*(F (x*y)/F x)) l (nhds (Real.Gamma (1+rho))) := by
  have hm : ∀ᶠ x in l, AEStronglyMeasurable
      (fun y => Real.exp (-y)*(F (x*y)/F x)) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun x =>
      (Real.continuous_exp.measurable.comp measurable_neg |>.mul
        ((hF.comp (measurable_const.mul measurable_id)).div_const (F x))).aestronglyMeasurable
  have hl : ∀ᵐ y : Real ∂volume.restrict (Ioi 0),
      Tendsto (fun x => Real.exp (-y)*(F (x*y)/F x))
        l (nhds (Real.exp (-y)*y^rho)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (hRatio y hy).const_mul _
  have h := tendsto_integral_filter_of_dominated_convergence B hm hBound hB hl
  have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (a := 1+rho) (r := 1) (by linarith) (by norm_num)
  have he : (∫ y : Real in Ioi 0, Real.exp (-y)*y^rho) =
      Real.Gamma (1+rho) := by
    rw [show (fun y : Real => Real.exp (-y)*y^rho) =
      (fun y : Real => y^rho*Real.exp (-y)) from funext (fun y => mul_comm _ _)]
    simpa only [add_sub_cancel_left,one_mul,one_div,inv_one,Real.one_rpow] using hg
  rwa [he] at h
