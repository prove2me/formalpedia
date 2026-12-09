-- Prove2me | solution 1 for Noba2021.Bridges.levyTripletExistenceWithChapterEight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:44:10.834608+00:00
-- url     : https://prove2.me/submissions/fc1e5e37-7ba4-4fbb-b6fd-05a15944d497

import Mathlib
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_84.hex_e1.Thm_Noba2021_Bridges_levyZeroGaussianWithChapterEight
import Theorems.hex_ee.hex_27.Thm_Noba2021_Bridges_levyPositiveGaussianWithChapterEight
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic


open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option autoImplicit false

theorem solution
    (T : ProbabilityTheory.LevyKhintchineTriple) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (μ : Measure Ω) (X : ℝ≥0 → Ω → ℝ),
        IsProbabilityMeasure μ ∧ IsLevyProcess X μ ∧
        (∀ t, Measurable (X t)) ∧
        ∀ (t : ℝ≥0) (ξ : ℝ),
          charFun (μ.map (X t)) ξ =
            Complex.exp ((((t : ℝ) : ℂ)) * Kyprianou.Ch01.levyTripleExponent T ξ) := by
  by_cases hzero : T.gaussianVariance = 0
  · exact Noba2021.Bridges.levyZeroGaussianWithChapterEight T hzero
  · have hpos : 0 < T.gaussianVariance :=
      lt_of_le_of_ne (show (0 : ℝ≥0) ≤ T.gaussianVariance from bot_le) (Ne.symm hzero)
    exact Noba2021.Bridges.levyPositiveGaussianWithChapterEight T hpos
