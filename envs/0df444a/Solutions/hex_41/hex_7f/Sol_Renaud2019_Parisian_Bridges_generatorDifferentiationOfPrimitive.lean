-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.generatorDifferentiationOfPrimitive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:46:49.754429+00:00
-- url     : https://prove2.me/submissions/f339cef5-b9da-4fd7-bdee-91319d4b32a5

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_10.hex_f6.Thm_AvramDividend_Classical_levyWeight_integrable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (F g : ℝ → ℝ) (hF : ∀ x, HasDerivAt F (g x) x)
    (x : ℝ) (S : Set ℝ) (hx : x ∈ S) (hS : S ∈ 𝓝 x)
    (hg : ∀ y ∈ S, DifferentiableAt ℝ g y)
    (hGauss : L.σ ≠ 0 → HasDerivAt (iteratedDeriv 2 F) (iteratedDeriv 2 g x) x)
    (hI : L.GeneratorIntegrable F x) (bound : ℝ → ℝ)
    (hInt : IntegrableOn bound (Iio (0:ℝ)) L.ν)
    (hB : ∀ y ∈ S, ∀ z < 0, ‖SpectrallyNegativeLevy.generatorIntegrand g y z‖ ≤ bound z) :
    HasDerivAt (L.generator F) (L.generator g x) x := by
  let μ := L.ν.restrict (Iio (0:ℝ))
  have hD (x : ℝ) : deriv F x = g x := (hF x).deriv
  have hFd : deriv F = g := funext hD
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hF x).continuousAt)
  have hgM : Measurable g := by rw [← hFd]; exact measurable_deriv _
  have hMeas (f : ℝ → ℝ) (hf : Measurable f) (y : ℝ) :
      Measurable (SpectrallyNegativeLevy.generatorIntegrand f y) :=
    ((hf.comp (measurable_const.add measurable_id)).sub measurable_const).sub
      ((measurable_const.mul measurable_id).mul (measurable_const.indicator measurableSet_Ioo))
  have hEnv : ∀ᵐ z ∂μ, ∀ y ∈ S, ‖SpectrallyNegativeLevy.generatorIntegrand g y z‖ ≤ bound z := by
    filter_upwards [ae_restrict_mem (μ := L.ν) measurableSet_Iio] with z hz
    exact fun y hy => hB y hy z hz
  have hBdiff (z : ℝ) (y : ℝ) (hy : y ∈ S) :
      HasDerivAt (fun y => SpectrallyNegativeLevy.generatorIntegrand F y z)
        (SpectrallyNegativeLevy.generatorIntegrand g y z) y := by
    have H := (hF (y+z)).comp y ((hasDerivAt_id' y).add_const z)
    have G := (((hg y hy).hasDerivAt.mul_const z).mul_const
      ((Ioo (-1 : ℝ) 1).indicator 1 z))
    unfold SpectrallyNegativeLevy.generatorIntegrand
    rw [hFd]
    have H' := ((H.sub (hF y)).sub G)
    change HasDerivAt (fun yy => F (yy+z)-F yy-g yy*z*(Ioo (-1 : ℝ) 1).indicator 1 z)
      (g (y+z)*1-g y-deriv g y*z*(Ioo (-1 : ℝ) 1).indicator 1 z) y at H'
    simpa only [mul_one] using H'
  have hJump := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := SpectrallyNegativeLevy.generatorIntegrand F)
    (F' := SpectrallyNegativeLevy.generatorIntegrand g) hS
    (Eventually.of_forall (fun y => (hMeas F hFc.measurable y).aestronglyMeasurable)) hI
    (hMeas g hgM x).aestronglyMeasurable hEnv hInt
    (Eventually.of_forall (fun z y hy => hBdiff z y hy))).2
  have hDiffusion : HasDerivAt (fun y => L.σ^2/2*iteratedDeriv 2 F y)
      (L.σ^2/2*iteratedDeriv 2 g x) x := by
    by_cases h : L.σ = 0
    · simpa [h] using (hasDerivAt_const x (0:ℝ))
    · exact (hGauss h).const_mul _
  have H := (hDiffusion.add ((hg x hx).hasDerivAt.const_mul L.c)).add hJump
  change HasDerivAt (fun y => L.σ^2/2*iteratedDeriv 2 F y+L.c*deriv F y +
      ∫ z in Iio (0:ℝ), SpectrallyNegativeLevy.generatorIntegrand F y z ∂L.ν)
    (L.σ^2/2*iteratedDeriv 2 g x+L.c*deriv g x+
      ∫ z in Iio (0:ℝ), SpectrallyNegativeLevy.generatorIntegrand g x z ∂L.ν) x
  rw [hFd]
  change HasDerivAt (fun y => L.σ^2/2*iteratedDeriv 2 F y+L.c*g y +
      ∫ z in Iio (0:ℝ), SpectrallyNegativeLevy.generatorIntegrand F y z ∂L.ν)
    (L.σ^2/2*iteratedDeriv 2 g x+L.c*deriv g x+
      ∫ z in Iio (0:ℝ), SpectrallyNegativeLevy.generatorIntegrand g x z ∂L.ν) x at H
  exact H
