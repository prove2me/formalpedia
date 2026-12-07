-- Prove2me | solution 2 for PI.ScRefExists.WF.hG_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:53:30.957077+00:00
-- url     : https://prove2.me/submissions/76580917-3653-4076-93b8-174283016b2f

import Mathlib
import Definitions.hex_9b.hex_8d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_PPAssemble
import Definitions.hex_ab.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_ThetaA
import Definitions.hex_a6.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_StarMemAp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S
open PI.ScRefExists.Sk
open Matrix
open PI PI.ScRefExists PI.ScRefExists.WF
variable (I : Formalism.MainNotions.S.AutInst)
theorem solution (x y : Fin I.n → I.E) : hG I x y = ∑ i, ∑ j, star (x i) * I.J i j * y j := by 
  rfl
