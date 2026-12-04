-- Prove2me | solution 1 for GroundTheory.PAdicHodge.APFData.le_F_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:32:49.068743+00:00
-- url     : https://prove2.me/submissions/c056dc5e-02ea-4aa6-973c-771163796b6e

import Mathlib
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_61.hex_6f.Def_GroundTheory_PAdicHodge_FieldOfNormsLocal
import Definitions.hex_56.hex_01.Def_GroundTheory_LocalFields_ExamplesCharZero
import Definitions.hex_65.hex_2c.Def_GroundTheory_PAdicHodge_FieldOfNormsAPF
import Theorems.hex_47.hex_ed.Thm_GroundTheory_PAdicHodge_upperField_le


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
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsGalois K Ω]
open GroundTheory.PAdicHodge.APFData
variable {L : IntermediateField K Ω} [IsGalois K L] (d : APFData L)
namespace GroundTheory.PAdicHodge.APFData
theorem _root_.solution (n : ℕ) : (d.F n : IntermediateField K Ω) ≤ L := upperField_le _
end GroundTheory.PAdicHodge.APFData
