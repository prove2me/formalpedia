-- Prove2me | solution 1 for norm_representative_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:17:24.669527+00:00
-- url     : https://prove2.me/submissions/21132e5f-7aa7-4748-95b3-56d1c8f1c1e9

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_7f.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_IsLoUniConjTranspose
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
import Definitions.hex_3c.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_NormRepMoveOfSteps
import Definitions.hex_05.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_NlamFrameMem
import Definitions.hex_f7.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_StepGram
import Definitions.hex_4e.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemXS
import Definitions.hex_b1.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_GlobEntry
import Definitions.hex_67.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemSpanO
import Definitions.hex_35.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXFinsetSum
import Definitions.hex_4d.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_TraceIntOfMulDd
import Definitions.hex_5e.hex_0b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NormRepChange
import Theorems.hex_c0.hex_79.Thm_PI_NRCW_normRepMove_of_steps
import Theorems.hex_8f.hex_6c.Thm_PI_NRCW_stepExp
import Theorems.hex_c6.hex_db.Thm_PI_NRCW_stepGlob
import Theorems.hex_2c.hex_94.Thm_PI_NRCW_stepGram
import Theorems.hex_68.hex_d9.Thm_PI_NRCW_stepLoc
import Theorems.hex_d3.hex_f1.Thm_PI_NRCW_stepTr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem _root_.solution (D : Formalism.BasicNotions.D7) (u u' : D.what₂.Word) (hS : Formalism.L2.SG.TermDef.TermStable D u u') (hE : Formalism.L2.SG.TermDef.TermEqIff D u u') (hF : Formalism.L2.SG.TermDef.TermFun D u u') (hP : Formalism.MainNotions.S.Lat.PrimeHyp D u (Formalism.MainNotions.S.Lat.Tu D u')) (hsig : (Formalism.MainNotions.S.VS D).SigOK) : PI.NormRepChange.NormRepMove D u u' :=
  PI.NRCW.normRepMove_of_steps D u u' hE (PI.NRCW.stepExp D) (PI.NRCW.stepGram D) (PI.NRCW.stepGlob D)
    (PI.NRCW.stepLoc D) (PI.NRCW.stepTr D)
