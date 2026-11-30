-- Prove2me | solution 1 for Kyprianou.Ch05.laplaceReverseInfinityRatio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T21:07:24.953733+00:00
-- url     : https://prove2.me/submissions/c821df48-e030-43f7-9fb8-84f07ceb4fb1

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Theorems.hex_c8.hex_04.Thm_Kyprianou_Ch05_cumulativeMonotoneReal
import Theorems.hex_c5.hex_02.Thm_Kyprianou_Ch05_cumulativeRatioEnvelopeInfinity
import Theorems.hex_59.hex_d0.Thm_Kyprianou_Ch05_laplacePolynomialEnvelopeIntegrable
import Theorems.hex_06.hex_56.Thm_Kyprianou_Ch05_laplaceCumulativeRatioLimit
import Theorems.hex_b6.hex_4a.Thm_Kyprianou_Ch05_laplaceScaledCumulativeRatio
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

/-- Apply the shared integral limit under the polynomial envelope. -/
theorem solution
    (U : Measure Real) (rho : Real) (hrho : 0 ≤ rho)
    (hs : U (Iio 0) = 0) (hf : ∀ a : Real, U (Icc 0 a) < ⊤)
    (hpos : ∀ᶠ x : Real in atTop, 0 < (U (Icc 0 x)).toReal)
    (hRatio : ∀ y : Real, 0 < y →
      Tendsto (fun x => (U (Icc 0 (x*y))).toReal/(U (Icc 0 x)).toReal)
        atTop (nhds (y^rho))) :
    Tendsto (fun x : Real => (positiveLaplace U (1/x)).toReal/(U (Icc 0 x)).toReal)
      atTop (nhds (Real.Gamma (1+rho))) := by
  let F : Real → Real := fun x => (U (Icc 0 x)).toReal
  let B : Real → Real := fun y => Real.exp (-y)*(1+(2*y)^(rho+1))
  have hm : Monotone F := cumulativeMonotoneReal U hf
  have hd : Tendsto (fun x => F (2*x)/F x) atTop (nhds ((2:Real)^rho)) := by
    simpa only [mul_comm] using hRatio 2 (by norm_num)
  have hb := cumulativeRatioEnvelopeInfinity F rho (rho+1) hrho (by linarith) hm
    (fun _ => ENNReal.toReal_nonneg) hpos hd
  have hB : IntegrableOn B (Ioi 0) :=
    laplacePolynomialEnvelopeIntegrable (rho+1) (by linarith)
  have hae : ∀ᶠ x : Real in atTop, ∀ᵐ y ∂volume.restrict (Ioi 0),
      ‖Real.exp (-y)*(F (x*y)/F x)‖ ≤ B y := by
    filter_upwards [hb] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact hx y hy
  have h := laplaceCumulativeRatioLimit F rho atTop hm.measurable hrho hRatio B hB hae
  apply h.congr'
  filter_upwards [hae,hpos,eventually_gt_atTop (0:Real)] with x hxb hxp hx
  have hmeas : AEStronglyMeasurable (fun y => Real.exp (-y)*(F (x*y)/F x))
      (volume.restrict (Ioi 0)) :=
    ((Real.continuous_exp.measurable.comp measurable_neg).mul
      ((hm.measurable.comp (measurable_const.mul measurable_id)).div_const (F x))).aestronglyMeasurable
  have hi := hB.mono' hmeas hxb
  exact (laplaceScaledCumulativeRatio U hs hf x hx hxp hi).2.symm
