-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.levyGeneratorScalesTest
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:05:28.081127+00:00
-- url     : https://prove2.me/submissions/18e20229-e49a-4114-ad6b-b20e08edc0e2

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (f : ℝ → ℝ) (c y : ℝ) :
    L.generator (fun z => c*f z) y = c*L.generator f y := by
  have H (z : ℝ) : SpectrallyNegativeLevy.generatorIntegrand (fun z => c*f z) y z =
      c*SpectrallyNegativeLevy.generatorIntegrand f y z := by
    unfold SpectrallyNegativeLevy.generatorIntegrand
    rw [deriv_const_mul_field]
    ring
  unfold SpectrallyNegativeLevy.generator
  simp_rw [H,integral_const_mul,deriv_const_mul_field,iteratedDeriv_const_mul_field]
  ring
