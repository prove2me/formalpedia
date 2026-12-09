-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.generatorResidualTransfer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:58:25.363119+00:00
-- url     : https://prove2.me/submissions/c3145df4-d584-4616-b1d5-7f8b564daa33

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model

open Filter Set MeasureTheory ProbabilityTheory AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (f g : ℝ → ℝ) (x : ℝ) (hx : x ≠ 0)
    (he : ∀ t ≤ x, f t = g t) (hd : deriv f x = deriv g x)
    (hi : L.GeneratorIntegrable g x) :
    IntegrableOn (jumpResidual f x) (Iio (0:ℝ)) L.ν := by
  apply Integrable.congr hi
  filter_upwards [ae_restrict_mem (μ := L.ν) measurableSet_Iio] with y hy
  rw [jumpResidual,if_neg hx]
  simp only [SpectrallyNegativeLevy.generatorIntegrand,hd,he x le_rfl,
    he (x+y) (by linarith [mem_Iio.mp hy])]
