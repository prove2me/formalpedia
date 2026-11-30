-- Prove2me | solution 1 for PI.IwaMeasEx.MG.mulEquivHaarChar_eq_of_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T05:15:32.961211+00:00
-- url     : https://prove2.me/submissions/ae6bc4c5-8fb8-4a06-9716-707e4adb00c7

import Mathlib
import Definitions.hex_c2.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MulEquivHaarCharEqOfChart
import Theorems.hex_a7.hex_50.Thm_PI_IwaMeasEx_MG_smul_cancel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.MG
open MeasureTheory Measure Topology Set
open scoped ENNReal NNReal
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]
variable {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [IsTopologicalAddGroup Y] [LocallyCompactSpace Y]
namespace PI.IwaMeasEx.MG
theorem _root_.solution (μ : Measure G) [IsHaarMeasure μ] [Regular μ] (ν : Measure Y)
    [IsAddHaarMeasure ν] [Regular ν] (χ : G → Y) (hχm : Measurable χ) (hχ : μ.map χ = ν) (φ : G ≃ₜ* G)
    (L : Y ≃ₜ+ Y) (h : ∀ x, χ (φ x) = L (χ x)) : mulEquivHaarChar φ = addEquivAddHaarChar L := by
  have hφ : Measurable φ := (map_continuous φ).measurable
  have hL : Measurable L := (map_continuous L).measurable
  have hcomp : χ ∘ φ = L ∘ χ := funext h
  have h1 : mulEquivHaarChar φ • map L ν = ν := by
    have e := congrArg (Measure.map χ) (mulEquivHaarChar_smul_map μ φ)
    rw [Measure.map_smul, Measure.map_map hχm hφ, hcomp, ← Measure.map_map hL hχm, hχ] at e
    exact e
  have h2 : addEquivAddHaarChar L • map L ν = ν := addEquivAddHaarChar_smul_map ν L
  have h3 : addEquivAddHaarChar L • ν = mulEquivHaarChar φ • ν := by
    calc addEquivAddHaarChar L • ν = addEquivAddHaarChar L • (mulEquivHaarChar φ • map L ν) := by rw [h1]
      _ = mulEquivHaarChar φ • (addEquivAddHaarChar L • map L ν) := by
        rw [smul_smul, smul_smul, mul_comm]
      _ = mulEquivHaarChar φ • ν := by rw [h2]
  exact (smul_cancel ν h3).symm
end PI.IwaMeasEx.MG
