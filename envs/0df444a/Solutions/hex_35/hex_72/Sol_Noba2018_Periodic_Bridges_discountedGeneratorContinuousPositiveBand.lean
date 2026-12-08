-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.discountedGeneratorContinuousPositiveBand
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:40:28.358908+00:00
-- url     : https://prove2.me/submissions/1c767d96-273d-44fd-8c54-4014dca5b798

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_5f.hex_f1.Thm_Noba2018_Periodic_generator_integrand_negative_compact_envelope
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (hz : ∀ x < 0, f x = 0)
    (hC : ContDiffOn ℝ 2 f (Ioi 0)) :
    ContinuousOn (discountedGenerator L q f) (Ioi 0) := by
  let ν := L.ν.restrict (Iio (0 : ℝ))
  let J := SpectrallyNegativeLevy.generatorIntegrand f
  have hD1 : ContinuousOn (deriv f) (Ioi 0) :=
    hC.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hcD : ContDiffOn ℝ 1 (deriv f) (Ioi 0) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).1 hC).2.2
  have hD2 : ContinuousOn (iteratedDeriv 2 f) (Ioi 0) := by
    rw [show iteratedDeriv 2 f = deriv (deriv f) by
      simpa only [iteratedDeriv_one] using (iteratedDeriv_succ (n := 1) (f := f))]
    exact hcD.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hJump : ContinuousOn (fun y => ∫ z, J y z ∂ν) (Ioi 0) := by
    intro x hx
    let l := x/2
    let u := x+1
    have hl : 0 < l := half_pos hx
    have hlx : l < x := half_lt_self hx
    have hxu : x < u := by dsimp [u]; linarith
    obtain ⟨C,hC0,hEnv⟩ := generator_integrand_negative_compact_envelope f hz
      hf.continuousOn l u hl (hlx.trans hxu).le (hC.of_le (by norm_num)) 2 (Or.inr rfl) (fun _ => hC)
    have hq : Integrable (fun z : ℝ => min 1 (z^2)) L.ν := by
      refine ⟨(by fun_prop), (hasFiniteIntegral_iff_ofReal (ae_of_all _ ?_)).2 L.ν_integrable⟩
      intro z
      positivity
    have hi : Integrable (fun z : ℝ => C*min 1 (z^2)) ν := hq.integrableOn.const_mul C
    have hCt : ContinuousWithinAt (fun y => ∫ z, J y z ∂ν) (Icc l u) x := by
      apply tendsto_integral_filter_of_dominated_convergence (fun z : ℝ => C*min 1 (z^2)) ?_ ?_ hi ?_
      · filter_upwards with y
        have hI : Measurable ((Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ)) :=
          (show Measurable (1 : ℝ → ℝ) from measurable_const).indicator measurableSet_Ioo
        exact (((hf.measurable.comp (measurable_const.add measurable_id)).sub measurable_const).sub
          ((measurable_const.mul measurable_id).mul hI)).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with y hy
        filter_upwards [ae_restrict_mem (μ := L.ν) (measurableSet_Iio (a := (0 : ℝ)))] with z hz
        simpa only [sq_abs] using hEnv y hy z hz
      · filter_upwards with z
        have hD : ContinuousAt (deriv f) x := (hD1 x hx).continuousAt (Ioi_mem_nhds hx)
        have hJ : ContinuousAt (fun y => J y z) x :=
          ((hf.continuousAt.comp (continuous_id.add continuous_const).continuousAt).sub hf.continuousAt).sub
          ((hD.mul continuousAt_const).mul continuousAt_const)
        exact hJ.continuousWithinAt
    exact (hCt.continuousAt (Icc_mem_nhds hlx hxu)).continuousWithinAt
  exact (((continuousOn_const.mul hD2).add (continuousOn_const.mul hD1)).add hJump).sub
    (continuousOn_const.mul hf.continuousOn)
