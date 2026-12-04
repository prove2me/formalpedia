-- Prove2me | solution 1 for GroundTheory.PAdicHodge.isScalarTower_base_inclAlgebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:41.268039+00:00
-- url     : https://prove2.me/submissions/e0eaa822-2469-4c5d-982e-e3f46620380d

import Mathlib
import Definitions.hex_65.hex_2c.Def_GroundTheory_PAdicHodge_FieldOfNormsAPF
import Definitions.hex_1e.hex_27.Def_GroundTheory_PAdicHodge_FieldOfNormsDef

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
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology IntermediateField
variable {K : Type*} [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω}
namespace GroundTheory.PAdicHodge
theorem _root_.solution {E E' : IntermediateField K Ω} (h : E ≤ E') :
    @IsScalarTower K E E' _ (inclAlgebra h).toSMul _ := by
  letI := inclAlgebra h
  exact IsScalarTower.of_algebraMap_eq fun x ↦ rfl
end GroundTheory.PAdicHodge
