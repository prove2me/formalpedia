-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.CntFormula.eichE_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:11:04.64859+00:00
-- url     : https://prove2.me/submissions/8851c206-456b-4b47-8756-648f1aa68775

import Mathlib
import Definitions.hex_35.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_EichLApply
import Definitions.hex_00.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_EichESymmApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution (D : Formalism.BasicNotions.D7) (a : Fin D.R.rS) (y0 : (VS D).V) (hy : InW D y0) (v : (VS D).V) :
    (eichE D a y0 hy).symm v = eichL D (D.sp.hypE a) (-((2 : D.host.E) • y0)) (-2 * (VS D).hT y0 y0) v := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
