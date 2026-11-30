-- Prove2me | solution 1 for GroundTheory.Global.lintegral_unitsMeasure_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:43:52.309136+00:00
-- url     : https://prove2.me/submissions/23357578-d30d-4cea-8ec0-a3a7b2abfdd1

import Mathlib
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory NumberField.mixedEmbedding
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
open GroundTheory GroundTheory.Global
noncomputable section
open InfinitePlace InfinitePlace.Completion
variable {K : Type*} [Field K]
namespace GroundTheory.Global
theorem _root_.solution {F : Type*} [NormedField F] [LocallyCompactSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F) (m : ℕ)
    {g : F → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u, g u ∂unitsMeasure μ m ≤ ∫⁻ z, ENNReal.ofReal (‖z‖ ^ m)⁻¹ * g z ∂μ := by
  have he := measurableEmbedding_units_val (F := F)
  calc ∫⁻ u, g u ∂unitsMeasure μ m
      = ∫⁻ z, g z ∂(Measure.map Units.val (unitsMeasure μ m)) := (he.lintegral_map g).symm
    _ = ∫⁻ z in Set.range Units.val, g z
          ∂(μ.withDensity fun x ↦ ENNReal.ofReal (‖x‖ ^ m)⁻¹) := by
        rw [unitsMeasure, he.map_comap]
    _ ≤ ∫⁻ z, g z ∂(μ.withDensity fun x ↦ ENNReal.ofReal (‖x‖ ^ m)⁻¹) :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ z, ENNReal.ofReal (‖z‖ ^ m)⁻¹ * g z ∂μ := by
        rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_density_unitsMeasure m) hg]
        rfl
end GroundTheory.Global
