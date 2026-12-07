-- Prove2me | solution 2 for PI.UnitaryDimensionFormula.unitaryCongruence.fmat_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:12:40.525915+00:00
-- url     : https://prove2.me/submissions/d75d2114-323d-4914-a916-cafdd257d44a

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst)
theorem solution : I.fmat 1 = 1 := by 
  first | rfl | exact map_one _
