-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.smoothedGeneratorDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:55:34.801753+00:00
-- url     : https://prove2.me/submissions/09a16770-80d8-4942-a365-a3f4aba9ab3b

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_41.hex_7f.Thm_Renaud2019_Parisian_Bridges_generatorDifferentiationOfPrimitive
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (F g Φ : ℝ → ℝ) (x : ℝ) (S : Set ℝ)
    (hx : x ∈ S) (hS : S ∈ 𝓝 x)
    (hAFd : ∀ y, HasDerivAt F (g y) y)
    (hAg : ContDiff ℝ 2 g)
    (hFA : Φ =ᶠ[𝓝 x] L.generator F)
    (hI : L.GeneratorIntegrable F x)
    (bound : ℝ → ℝ) (hInt : IntegrableOn bound (Iio (0:ℝ)) L.ν)
    (hB : ∀ y ∈ S, ∀ z < 0, ‖SpectrallyNegativeLevy.generatorIntegrand g y z‖ ≤ bound z) :
    HasDerivAt Φ (L.generator g x) x := by
  have hFg : deriv F = g := funext (fun z => (hAFd z).deriv)
  have hg (y : ℝ) : DifferentiableAt ℝ g y := hAg.differentiable (by norm_num) y
  have hg' : DifferentiableAt ℝ (deriv g) x := by
    have h2 : (1:WithTop ℕ∞)+1 = 2 := by decide
    have H : ContDiff ℝ ((1:WithTop ℕ∞)+1) g := h2.symm ▸ hAg
    exact H.deriv'.differentiable (by norm_num) x
  have hGauss (hσ : L.σ ≠ 0) : HasDerivAt (iteratedDeriv 2 F) (iteratedDeriv 2 g x) x := by
    simp only [show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ',iteratedDeriv_one,iteratedDeriv_zero,hFg]
    exact hg'.hasDerivAt
  have H := Renaud2019.Parisian.Bridges.generatorDifferentiationOfPrimitive L F g hAFd x S hx hS
    (fun y _ => hg y) hGauss hI bound hInt hB
  exact H.congr_of_eventuallyEq hFA
