-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.hZF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:33:01.934291+00:00
-- url     : https://prove2.me/submissions/690078a9-e2c1-4470-97bb-2ed414f216cb

import Mathlib
import Definitions.hex_e8.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFRepFin
import Definitions.hex_2d.hex_49.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_WeightPositive
import Definitions.hex_35.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_EichLApply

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
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution (D : Formalism.BasicNotions.D7) (i : Fin D.R.rS) : (VS D).hT D.sp.zm (D.sp.hypF i) = 0 := by exact (D.sp.hyp_orthz i).2
end PI.UnitaryGroupMassFormula.CntFormula
