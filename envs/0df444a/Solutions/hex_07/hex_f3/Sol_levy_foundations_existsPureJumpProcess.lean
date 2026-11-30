-- Prove2me | solution 1 for levy_foundations_existsPureJumpProcess
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-05T20:16:45.181233+00:00
-- url     : https://prove2.me/submissions/05083bb8-d2ad-4959-9653-97f2a1c30497

import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Definitions.hex_bd.hex_e1.Def_levy_foundations_isLevyMeasure
import Definitions.hex_84.hex_12.Def_levy_foundations_levyKhintchineTriple
import Definitions.hex_01.hex_c6.Def_levy_foundations_exponent
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
import Definitions.hex_34.hex_d0.Def_LeanLevy_RandomMeasure_LevyJumpPath
import Theorems.hex_98.hex_08.Thm_levy_foundations_sigmaFinite
import Theorems.hex_04.hex_6c.Thm_ProbabilityTheory_exists_isPoissonPointFamily
import Theorems.hex_70.hex_26.Thm_ProbabilityTheory_isLevyProcess_levyJumpPath
import Theorems.hex_93.hex_85.Thm_ProbabilityTheory_measurable_levyJumpPath
import Theorems.hex_62.hex_1e.Thm_ProbabilityTheory_charFun_map_levyJumpPath

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory
open scoped NNReal ENNReal

/-- Transplant the source Poisson-path construction into the public Lévy definitions. -/
theorem solution (b : ℝ) {ν : Measure ℝ} (hν : LevyFoundations.isLevyMeasure ν) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (X : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure μ ∧ LevyFoundations.IsLevyProcess X μ ∧
      (∀ t, Measurable (X t)) ∧
      ∀ (t : ℝ≥0) (ξ : ℝ),
        charFun (μ.map (X t)) ξ =
          Complex.exp (((t : ℝ) : ℂ) *
            LevyFoundations.exponent
              (LevyFoundations.LevyKhintchineTriple.mk b 0 ν hν) ξ) := by
  have hν' : ProbabilityTheory.IsLevyMeasure ν := hν
  haveI : SigmaFinite ν := levy_foundations_sigmaFinite ν hν
  obtain ⟨Ω, mΩ, μ, K, P, hprob, hd⟩ :=
    ProbabilityTheory.exists_isPoissonPointFamily ((volume : Measure ℝ).prod ν)
  let Y := ProbabilityTheory.levyJumpPath hd hν' b
  have hsource : ProbabilityTheory.IsLevyProcess Y μ :=
    ProbabilityTheory.isLevyProcess_levyJumpPath hd hν' b
  have hpublic : LevyFoundations.IsLevyProcess Y μ := by
    refine ⟨hsource.start_zero, ?_, ?_, ?_⟩
    · exact hsource.indep_increments
    · exact hsource.stationary_increments
    · exact hsource.cadlag_ae
  refine ⟨Ω, mΩ, μ, Y, hprob, hpublic, ?_, ?_⟩
  · intro t
    exact ProbabilityTheory.measurable_levyJumpPath hd hν' b t
  · intro t ξ
    exact ProbabilityTheory.charFun_map_levyJumpPath hd hν' b t ξ
