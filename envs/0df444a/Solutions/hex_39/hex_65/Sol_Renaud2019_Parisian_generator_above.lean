-- Prove2me | solution 1 for Renaud2019.Parisian.generator_above
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:02:21.26985+00:00
-- url     : https://prove2.me/submissions/3493e2a5-8010-4aae-b018-1b8704fa0c94
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_71.hex_7c.Thm_Renaud2019_Parisian_Bridges_riskRootScaleDomain
import Theorems.hex_ae.hex_7f.Thm_Renaud2019_Parisian_Bridges_expWeightedScalePrimitive
import Theorems.hex_1d.hex_6e.Thm_Renaud2019_Parisian_Bridges_scalePrimitiveGeneratorOfDomain
import Theorems.hex_4e.hex_ed.Thm_Renaud2019_Parisian_Bridges_causalScaleConvolutionOfPrimitive
import Theorems.hex_13.hex_f2.Thm_Renaud2019_Parisian_Bridges_parisianScaleHarmonicOfPrimitive
import Theorems.hex_a5.hex_4a.Thm_Renaud2019_Parisian_Bridges_affineProfileGeneratorIntegrable
import Theorems.hex_13.hex_e0.Thm_Renaud2019_Parisian_Bridges_generatorAboveOfScaleHarmonic
import Theorems.hex_f0.hex_6d.Thm_Renaud2019_Parisian_second_scale_identities
import Theorems.hex_c1.hex_d6.Thm_Renaud2019_Parisian_logconvex_derivatives
import Theorems.hex_c3.hex_b0.Thm_Renaud2019_Parisian_proposition2
import Theorems.hex_73.hex_23.Thm_AvramDividend_Classical_unbounded_scale_zero_origin_nonnegative_discount
import Mathlib.Analysis.Calculus.Deriv.Mul
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

open Renaud2019.Parisian Renaud2019.Parisian.Bridges

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hpositiveRoot : 0 < phi L q)
    (hlc : LogConvexTail L) :
let b := parisianBarrier L p q W
    let f := barrierProfile L p q W b
    ∀ x > b, killedGenerator L p q f x ≤ 0 := by
  let θ := phi L (p+q)
  let Z := parisianScale L p q W
  let g := parisianDeriv L p q W
  let b := parisianBarrier L p q W
  let E (y : ℝ) := Real.exp (θ*y)
  have he (y : ℝ) : HasDerivAt E (θ*E y) y := by
    simpa [E, mul_comm (Real.exp _) θ] using (((hasDerivAt_id y).const_mul θ).exp)
  have hEc : Continuous E := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  obtain ⟨hθ,hψ,_,hZneg,_,hZder,_,hZcont,hZmono,hZpos,hgpos⟩ :=
    second_scale_identities L hL p q hp hq W hW
  obtain ⟨hW1,_,_,hgConv,_,_,_,_⟩ :=
    logconvex_derivatives L hL p q hp hq W hW hpositiveRoot hlc
  have harg := proposition2 L hL p q hp hq W hW hpositiveRoot hlc
  have hb : 0 ≤ b := harg.2.1
  have hmin : ∀ t ≥ 0, g b ≤ g t := harg.1.1.2
  have hW0 : 0 < L.σ → W 0 = 0 := by
    intro hσ
    exact unbounded_scale_zero_origin_nonnegative_discount L
      (fun h => hσ.ne' h.1) q hq W hW
  have hDom := riskRootScaleDomain L hL q hq
  have hU := scalePrimitiveGeneratorOfDomain L q (phi L q) hpositiveRoot.le
    (fun t ht => (hDom.2 t (hpositiveRoot.le.trans ht.le)).1 ht) W hW0 hW hW1
  have hC (s : ℝ) (hs : 0 < s) :=
    (causalScaleConvolutionOfPrimitive L q W hW hW1 hW0 hU E
      (fun y => θ*E y) hEc.measurable (fun y _ => (Real.exp_pos _).le)
      (fun y _ => he y) (continuous_const.mul hEc).continuousOn s hs).2
  have hZG := parisianScaleHarmonicOfPrimitive L p q W hW hW1 hθ.le hψ
    (expWeightedScalePrimitive L p q W hW hψ) hU hC
  exact generatorAboveOfScaleHarmonic L p q hq W b hb hZcont hZmono (hZpos b).le
    (hgpos b hb) hgConv.convexOn hmin (fun t ht => (hZder t ht).1) hZG
    (fun t ht => affineProfileGeneratorIntegrable L p q W b t ht
      hZcont hZmono (fun y => (hZpos y).le) (hgpos b hb))
