-- Prove2me | solution 1 for GroundTheory.LocalField.isGreatest_conductor_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:52:56.965834+00:00
-- url     : https://prove2.me/submissions/73a4e632-eccf-4fb7-9cda-5443629feeba

import Mathlib
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Theorems.hex_7e.hex_f7.Thm_GroundTheory_LocalField_upperRamificationGroup_eq_bot_iff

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
open ValuativeRel
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
variable (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L]
namespace GroundTheory.LocalField
theorem _root_.solution (hL : L ≠ ⊥) :
    IsGreatest {v : ℝ | upperRamificationGroup K L v ≠ ⊥} ((conductor L : ℝ) - 1) := by
  refine ⟨?_, fun v hv => ?_⟩
  · show upperRamificationGroup K L _ ≠ ⊥
    rw [Ne, upperRamificationGroup_eq_bot_iff L hL]
    exact lt_irrefl _
  · have hv' : ¬ ((conductor L : ℝ) - 1 < v) := fun h => hv ((upperRamificationGroup_eq_bot_iff L hL v).2 h)
    exact not_lt.1 hv'
end GroundTheory.LocalField
