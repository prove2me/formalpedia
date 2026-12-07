-- Prove2me | solution 3 for GroundTheory.LocalField.normedField_topology
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:37:04.861755+00:00
-- url     : https://prove2.me/submissions/795156da-4eb0-4171-bec6-4da4e3e41d2f

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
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
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
theorem solution :
    (normedField K).toUniformSpace.toTopologicalSpace = ‹TopologicalSpace K› := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
