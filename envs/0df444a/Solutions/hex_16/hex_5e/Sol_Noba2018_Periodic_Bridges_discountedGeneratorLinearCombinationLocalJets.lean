-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.discountedGeneratorLinearCombinationLocalJets
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:24:35.040477+00:00
-- url     : https://prove2.me/submissions/1454e69b-9f5a-4cd9-864b-c4a26b527ad1

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (q x a b : ℝ)
    (f g : ℝ → ℝ)
    (hf : L.GeneratorIntegrable f x) (hg : L.GeneratorIntegrable g x)
    (hDf : DifferentiableAt ℝ f x) (hDg : DifferentiableAt ℝ g x)
    (hSecond : L.σ = 0 ∨ ((∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ g z) ∧
      DifferentiableAt ℝ (deriv f) x ∧ DifferentiableAt ℝ (deriv g) x)) :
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
    rcases hSecond with hσ|⟨hnear,hf2,hg2⟩
    · simp [hσ]
    · have he : deriv F =ᶠ[𝓝 x] fun z => a*deriv f z+b*deriv g z := by
        filter_upwards [hnear] with z hz
        dsimp [F]
        rw [deriv_fun_add (hz.1.const_mul a) (hz.2.const_mul b),
          deriv_const_mul_field,deriv_const_mul_field]
      have hI (p : ℝ → ℝ) : iteratedDeriv 2 p = deriv (deriv p) := by
        simpa only [iteratedDeriv_one] using (iteratedDeriv_succ (n := 1) (f := p))
      rw [hI F,hI f,hI g,he.deriv_eq,deriv_fun_add (hf2.const_mul a) (hg2.const_mul b),
        deriv_const_mul_field,deriv_const_mul_field]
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
