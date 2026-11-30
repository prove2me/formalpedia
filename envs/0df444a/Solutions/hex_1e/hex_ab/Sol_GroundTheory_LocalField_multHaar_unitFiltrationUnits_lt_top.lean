-- Prove2me | solution 1 for GroundTheory.LocalField.multHaar_unitFiltrationUnits_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:43:06.011492+00:00
-- url     : https://prove2.me/submissions/f65858e9-c368-4564-a067-729a3aa57641

import Mathlib
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Theorems.hex_fe.hex_2d.Thm_GroundTheory_LocalField_multHaar_unitFiltrationUnits_zero
import Theorems.hex_bd.hex_6a.Thm_GroundTheory_LocalField_unitFiltrationUnits_antitone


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
open GroundTheory GroundTheory.LocalField
open ValuativeRel MeasureTheory Measure Topology Filter
open scoped WithZero NNReal ENNReal Pointwise
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable [MeasurableSpace K] [BorelSpace K]
namespace GroundTheory.LocalField
theorem _root_.solution (c : ℕ) :
    multHaar K (unitFiltrationUnits K c) < ∞ := by
  refine (measure_mono (unitFiltrationUnits_antitone (Nat.zero_le c))).trans_lt ?_
  rw [multHaar_unitFiltrationUnits_zero]
  exact ENNReal.one_lt_top
end GroundTheory.LocalField
