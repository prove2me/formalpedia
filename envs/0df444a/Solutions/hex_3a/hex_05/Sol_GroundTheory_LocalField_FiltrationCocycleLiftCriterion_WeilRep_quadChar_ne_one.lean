-- Prove2me | solution 1 for GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep.quadChar_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:16:43.880488+00:00
-- url     : https://prove2.me/submissions/878f5a5d-3e7f-4877-8c29-484145fe3d51

import Mathlib
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_8a.hex_39.Def_GroundTheory_LocalFields_LocalFourierTrace
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_0d.hex_85.Def_GroundTheory_LocalFields_NormCorrespondence
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Theorems.hex_12.hex_18.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_quadChar_eq_one_iff
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply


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
theorem _root_.solution : quadChar K E ≠ 1 := by
  intro h
  have htop : (normUnits K E).range = ⊤ := by
    refine eq_top_iff.2 fun t _ => ?_
    rw [← quadChar_eq_one_iff, h, MonoidHom.one_apply]
  have := index_range_normUnits_eq_two K E
  rw [htop, Subgroup.index_top] at this
  norm_num at this
end GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
