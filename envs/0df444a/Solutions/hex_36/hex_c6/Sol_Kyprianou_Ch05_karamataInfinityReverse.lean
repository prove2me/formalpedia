-- Prove2me | solution 1 for Kyprianou.Ch05.karamataInfinityReverse
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:27:52.13922+00:00
-- url     : https://prove2.me/submissions/72da1fea-2bdb-4a25-8fbd-45c4354ff416

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Theorems.hex_8a.hex_90.Thm_Kyprianou_Ch05_cumulativeFiniteFromInfinityAsymptotic
import Theorems.hex_4d.hex_05.Thm_Kyprianou_Ch05_regularVariationRatioFromNormalised
import Theorems.hex_1a.hex_f8.Thm_Kyprianou_Ch05_laplaceReverseInfinityRatio
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

/-- The cumulative ratio limit gives the Abelian implication at infinity. -/
theorem solution
    (U : Measure Real) (L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtInfinity L) (hRho : 0 ≤ rho)
    (hSupport : U (Iio 0) = 0) :
    Tendsto (fun x : Real => (cumulativePotential U x).toReal / (x ^ rho * L x / Real.Gamma (1 + rho))) atTop (nhds 1) →
    Tendsto (fun theta : Real => (positiveLaplace U theta).toReal / (theta ^ (-rho) * L (1 / theta))) (nhdsWithin (0 : Real) (Ioi 0)) (nhds 1) := by
  intro h
  let F : Real → Real := fun x => (U (Icc 0 x)).toReal
  have hg : 0 < Real.Gamma (1+rho) := Real.Gamma_pos_of_pos (by linarith)
  have hf := cumulativeFiniteFromInfinityAsymptotic U
    (fun x => x^rho*L x/Real.Gamma (1+rho))
    (fun x hx => div_pos (mul_pos (Real.rpow_pos_of_pos hx _) (hL.1 x hx)) hg) h
  have hp : ∀ᶠ x : Real in atTop, 0 < F x := by
    filter_upwards [h.eventually (Ioi_mem_nhds (by norm_num : (0:Real)<1)),
      eventually_gt_atTop (0:Real)] with x hx hxp
    have hd : 0 < x^rho*L x/Real.Gamma (1+rho) :=
      div_pos (mul_pos (Real.rpow_pos_of_pos hxp _) (hL.1 x hxp)) hg
    exact (div_pos_iff.mp hx).resolve_right (fun hh => hd.not_gt hh.2) |>.1
  have hr (y : Real) (hy : 0 < y) :
      Tendsto (fun x => F (x*y)/F x) atTop (nhds (y^rho)) := by
    simpa only [mul_comm] using
      (regularVariationRatioFromNormalised F L rho (Real.Gamma (1+rho)) atTop hg
        (eventually_gt_atTop 0) hL.1
        (fun a ha => tendsto_id.const_mul_atTop ha)
        (fun a ha => by simpa [Real.rpow_zero] using hL.2 a ha) h y hy)
  have hl := laplaceReverseInfinityRatio U rho hRho hSupport hf hp hr
  have hn := (hl.mul h).div_const (Real.Gamma (1+rho))
  simp only [mul_one,div_self hg.ne'] at hn
  have he : Tendsto (fun x : Real => (positiveLaplace U (1/x)).toReal / (x^rho*L x))
      atTop (nhds 1) := by
    apply hn.congr'
    filter_upwards [hp,eventually_gt_atTop (0:Real)] with x hx hxp
    change (positiveLaplace U (1/x)).toReal/F x *
      (F x/(x^rho*L x/Real.Gamma (1+rho)))/Real.Gamma (1+rho) = _
    field_simp [hx.ne',hg.ne',(Real.rpow_pos_of_pos hxp rho).ne',(hL.1 x hxp).ne']
  apply (he.comp tendsto_inv_nhdsGT_zero).congr'
  have hmem : ∀ᶠ x : Real in nhdsWithin 0 (Ioi 0), x ∈ Ioi 0 := self_mem_nhdsWithin
  filter_upwards [hmem] with x hx
  have hx0 : 0 < x := hx
  simp only [Function.comp_apply,one_div,inv_inv,Real.inv_rpow hx0.le,Real.rpow_neg hx0.le]
