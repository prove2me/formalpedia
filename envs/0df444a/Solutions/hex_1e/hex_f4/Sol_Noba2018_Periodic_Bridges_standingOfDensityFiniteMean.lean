-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.standingOfDensityFiniteMean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:50:56.152223+00:00
-- url     : https://prove2.me/submissions/c1dc682c-16ff-4fc4-a19e-ba99e90083a4

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (hcm : KLP2012.CompletelyMonotoneDensity L) (hmean : Integrable (L.X 1) P) : L.Standing := by
  obtain ⟨f,hf,_⟩ := hcm
  refine ⟨hL.1,hmean,Or.inr (Or.inr ?_)⟩
  rw [hf.2.2]
  exact withDensity_absolutelyContinuous _ _
