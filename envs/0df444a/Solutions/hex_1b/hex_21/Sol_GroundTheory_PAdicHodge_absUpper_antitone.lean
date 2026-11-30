-- Prove2me | solution 1 for GroundTheory.PAdicHodge.absUpper_antitone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:28:48.924921+00:00
-- url     : https://prove2.me/submissions/bf0c6d8f-e184-4d8b-9845-db852935cbf5

import Mathlib
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_12.hex_15.Def_GroundTheory_PAdicHodge_FieldOfNormsUpper
import Theorems.hex_7c.hex_19.Thm_GroundTheory_LocalField_upperRamificationGroup_antitone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel IntermediateField
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ω : Type*) [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {K Ω}
variable (K Ω)
namespace GroundTheory.PAdicHodge
theorem _root_.solution : Antitone (absUpper K Ω) :=
  fun _ _ h _ hσ M ↦ upperRamificationGroup_antitone K _ h (hσ M)
end GroundTheory.PAdicHodge
