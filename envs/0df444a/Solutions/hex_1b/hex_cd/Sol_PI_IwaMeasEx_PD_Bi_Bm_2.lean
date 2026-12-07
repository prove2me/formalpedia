-- Prove2me | solution 2 for PI.IwaMeasEx.PD.Bi_Bm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:13:42.150269+00:00
-- url     : https://prove2.me/submissions/a17ad59b-bd01-4334-9f49-ac0a40810f13

import Definitions.hex_ea.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MemLeviGLOf
import Definitions.hex_c8.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AntiLevWittJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.PD
open Matrix NumberField Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates Formalism.L2.S.S7.DensDefs Formalism.L2.S.S7.WittLeviSubgroups
open scoped TensorProduct
variable {I : AutInst} {J : ℕ} (Fr : WittFrame I J)
theorem solution : Bi Fr * Bm Fr = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
