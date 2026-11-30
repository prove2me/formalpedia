-- Prove2me | solution 1 for GroundTheory.LocalField.isUnramified_iff_finrank_residueField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T00:13:36.072965+00:00
-- url     : https://prove2.me/submissions/c5b6dfb9-fe36-4a2f-9bd4-384dfebaa42b

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_88.hex_9a.Def_GroundTheory_LocalFields_UnramifiedDefs
import Theorems.hex_aa.hex_d3.Thm_GroundTheory_LocalField_isUnramified_iff_residueDegree_eq_finrank
import Theorems.hex_08.hex_74.Thm_GroundTheory_LocalField_residueDegree_eq_finrank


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
open ValuativeRel
variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
namespace GroundTheory.LocalField
theorem _root_.solution :
    IsUnramified K L ↔ Module.finrank 𝓀[K] 𝓀[L] = Module.finrank K L := by
  rw [isUnramified_iff_residueDegree_eq_finrank, residueDegree_eq_finrank]
end GroundTheory.LocalField
