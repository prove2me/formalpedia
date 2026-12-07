-- Prove2me | solution 3 for GroundTheory.LocalField.finiteExtensionStructure_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:47:32.654483+00:00
-- url     : https://prove2.me/submissions/172f02ab-4d2c-4285-b92c-3814f31b8e02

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
  (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
theorem solution :
    (finiteExtensionStructure K L).top =
      (spectralNormedField K L).toUniformSpace.toTopologicalSpace := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
