-- Prove2me | solution 1 for GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep.map_conj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:12:03.491615+00:00
-- url     : https://prove2.me/submissions/1495eae6-58b3-4903-a019-7844e0fcbf05

import Mathlib
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_8a.hex_39.Def_GroundTheory_LocalFields_LocalFourierTrace
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_0d.hex_85.Def_GroundTheory_LocalFields_NormCorrespondence
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Theorems.hex_82.hex_28.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_coe_conjContinuousAddEquiv
import Theorems.hex_fc.hex_0b.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_conj_preimage_valBall
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_47.hex_df.Thm_GroundTheory_LocalField_coe_valBall_zero
import Theorems.hex_14.hex_6e.Thm_GroundTheory_LocalField_eq_smul_haarIntegers
import Theorems.hex_bf.hex_40.Thm_GroundTheory_LocalField_measurableSet_valBall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FiltrationCocycleLiftCriterion
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open ValuativeRel MeasureTheory Measure Topology Filter Polynomial
open scoped NNReal ENNReal
variable {K E : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra K E] [ValuativeExtension K E] [FiniteDimensional K E] [Algebra.IsSeparable K E]
  [hE : Fact (Module.finrank K E = 2)]
namespace GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
theorem _root_.solution [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ.map (conj K E) = μ := by
  have hH : (μ.map (conj K E)).IsAddHaarMeasure := by
    rw [← coe_conjContinuousAddEquiv]
    exact ContinuousAddEquiv.isAddHaarMeasure_map μ _
  rw [eq_smul_haarIntegers (μ.map (conj K E)), ← coe_valBall_zero,
    Measure.map_apply continuous_conj.measurable (measurableSet_valBall 0), conj_preimage_valBall,
    coe_valBall_zero, ← eq_smul_haarIntegers μ]
end GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
