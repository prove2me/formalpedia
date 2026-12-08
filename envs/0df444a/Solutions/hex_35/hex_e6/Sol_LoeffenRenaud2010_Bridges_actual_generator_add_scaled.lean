-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_generator_add_scaled
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:53:58.817992+00:00
-- url     : https://prove2.me/submissions/01a8fdac-471b-4d75-816f-225a580da3bb

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (f g : ℝ → ℝ) (c x : ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hGauss : X.σ = 0 ∨ (ContDiffAt ℝ 2 f x ∧ ContDiffAt ℝ 2 g x))
    (hfI : X.GeneratorIntegrable f x) (hgI : X.GeneratorIntegrable g x) :
    X.GeneratorIntegrable (fun y => f y+c*g y) x ∧
    X.generator (fun y => f y+c*g y) x = X.generator f x+c*X.generator g x := by
  let h := fun y => f y+c*g y
  have hd : deriv h x = deriv f x + c*deriv g x := by
    exact (hf.hasDerivAt.add (hg.hasDerivAt.const_mul c)).deriv
  have hD (y : ℝ) : SpectrallyNegativeLevy.generatorIntegrand h x y =
      SpectrallyNegativeLevy.generatorIntegrand f x y+c*SpectrallyNegativeLevy.generatorIntegrand g x y := by
    simp only [SpectrallyNegativeLevy.generatorIntegrand,hd,h]
    ring
  have hfun : SpectrallyNegativeLevy.generatorIntegrand h x =
      fun y => SpectrallyNegativeLevy.generatorIntegrand f x y+c*SpectrallyNegativeLevy.generatorIntegrand g x y :=
    funext hD
  have hJ : X.GeneratorIntegrable h x := by
    change IntegrableOn (SpectrallyNegativeLevy.generatorIntegrand h x) (Iio (0 : ℝ)) X.ν
    rw [hfun]
    exact hfI.add (hgI.const_mul c)
  refine ⟨hJ,?_⟩
  have hgI' : IntegrableOn (fun y => c*SpectrallyNegativeLevy.generatorIntegrand g x y) (Iio (0 : ℝ)) X.ν :=
    hgI.const_mul c
  have hGauss' : X.σ^2/2*iteratedDeriv 2 h x =
      X.σ^2/2*(iteratedDeriv 2 f x + c*iteratedDeriv 2 g x) := by
    rcases hGauss with hσ | ⟨hf',hg'⟩
    · simp [hσ]
    · have hcont : ContDiffAt ℝ 2 (fun y => c*g y) x := contDiffAt_const.mul hg'
      have he := iteratedDeriv_add (n := 2) hf' hcont
      change iteratedDeriv 2 h x = iteratedDeriv 2 f x + iteratedDeriv 2 (fun y => c*g y) x at he
      rw [he,iteratedDeriv_const_mul c hg']
  change X.generator h x = _
  rw [SpectrallyNegativeLevy.generator,hd,hGauss',hfun,integral_add hfI hgI',integral_const_mul,
    SpectrallyNegativeLevy.generator,SpectrallyNegativeLevy.generator]
  ring
