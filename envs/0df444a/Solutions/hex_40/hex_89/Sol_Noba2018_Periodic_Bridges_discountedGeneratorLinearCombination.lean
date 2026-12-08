-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.discountedGeneratorLinearCombination
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:36:15.776763+00:00
-- url     : https://prove2.me/submissions/729c7569-5626-42e8-9788-07769081c3f3

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (q x a b : ℝ)
    (f g : ℝ → ℝ)
    (hf : L.GeneratorIntegrable f x) (hg : L.GeneratorIntegrable g x)
    (hDf : DifferentiableAt ℝ f x) (hDg : DifferentiableAt ℝ g x)
    (hSecond : L.σ = 0 ∨ (ContDiffAt ℝ 2 f x ∧ ContDiffAt ℝ 2 g x)) :
    let F (z : ℝ) := a*f z+b*g z
    L.GeneratorIntegrable F x ∧ discountedGenerator L q F x =
       a*discountedGenerator L q f x+b*discountedGenerator L q g x := by
  let F (z : ℝ) := a*f z+b*g z
  let J := SpectrallyNegativeLevy.generatorIntegrand
  have hD : deriv F x = a*deriv f x+b*deriv g x := by
    dsimp [F]
    rw [deriv_fun_add (hDf.const_mul a) (hDg.const_mul b),
      deriv_const_mul_field,deriv_const_mul_field]
  have hD2 : L.σ^2/2*iteratedDeriv 2 F x =
      L.σ^2/2*(a*iteratedDeriv 2 f x+b*iteratedDeriv 2 g x) := by
    rcases hSecond with hσ|⟨hf2,hg2⟩
    · simp [hσ]
    · have ha : ContDiffAt ℝ 2 (fun z => a*f z) x := contDiffAt_const.mul hf2
      have hb : ContDiffAt ℝ 2 (fun z => b*g z) x := contDiffAt_const.mul hg2
      dsimp [F]
      rw [iteratedDeriv_fun_add ha hb,iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field]
  have hJ : J F x = (fun z => a*J f x z+b*J g x z) := by
    funext z
    dsimp [J,SpectrallyNegativeLevy.generatorIntegrand,F]
    rw [show deriv (fun z => a*f z+b*g z) x = a*deriv f x+b*deriv g x from hD]
    ring
  have hfa : IntegrableOn (fun z => a*J f x z) (Iio 0) L.ν := hf.const_mul a
  have hgb : IntegrableOn (fun z => b*J g x z) (Iio 0) L.ν := hg.const_mul b
  refine ⟨?_,?_⟩
  · change IntegrableOn (J F x) (Iio 0) L.ν
    rw [hJ]
    exact hfa.add hgb
  · unfold discountedGenerator SpectrallyNegativeLevy.generator
    rw [hD,hD2]
    change L.σ^2/2*(a*iteratedDeriv 2 f x+b*iteratedDeriv 2 g x) +
        L.c*(a*deriv f x+b*deriv g x) + (∫ y in Iio (0:ℝ), J F x y ∂L.ν) -
        q*F x = _
    rw [hJ,integral_add hfa hgb,integral_const_mul,integral_const_mul]
    dsimp [F]
    ring
