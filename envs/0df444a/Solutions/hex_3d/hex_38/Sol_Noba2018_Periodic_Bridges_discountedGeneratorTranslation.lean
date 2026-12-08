-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.discountedGeneratorTranslation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:41:43.738487+00:00
-- url     : https://prove2.me/submissions/97d04329-ecf8-4c84-895e-4c86dae5ddb5

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ)
    (q a x : ℝ) :
    let F (u : ℝ) := f (u-a)
    (L.GeneratorIntegrable F (x+a) ↔ L.GeneratorIntegrable f x) ∧
      discountedGenerator L q F (x+a) = discountedGenerator L q f x := by
  let F (u : ℝ) := f (u-a)
  have he : SpectrallyNegativeLevy.generatorIntegrand F (x+a) =
      SpectrallyNegativeLevy.generatorIntegrand f x := by
    funext z
    unfold SpectrallyNegativeLevy.generatorIntegrand F
    rw [deriv_comp_sub_const]
    have h : x+a+z-a = x+z := by ring
    simp only [h,add_sub_cancel_right]
  refine ⟨?_,?_⟩
  · unfold SpectrallyNegativeLevy.GeneratorIntegrable
    rw [he]
  · unfold discountedGenerator SpectrallyNegativeLevy.generator
    rw [he]
    simp only [F,iteratedDeriv_comp_sub_const,deriv_comp_sub_const,add_sub_cancel_right]
