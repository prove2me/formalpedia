-- Prove2me | solution 1 for PI.CntNotIntW.notIntAll_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:08:13.062657+00:00
-- url     : https://prove2.me/submissions/0b98b5f9-ddc2-4c5d-9ed8-708ce5695cd8

import Mathlib
import Definitions.hex_34.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseMulEquiv
import Definitions.hex_04.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NotIntAllOfLoc
import Theorems.hex_33.hex_f0.Thm_PI_CntNotIntW_intG_of
import Theorems.hex_f0.hex_98.Thm_PI_CntNotIntW_notIntAll_of_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotIntW
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.CntNotIntW
theorem _root_.solution (hL : LocGen) (hN : NormG) : PI.CntLocalParts.NotIntAll :=
  notIntAll_of_gen hL (intG_of hN)
end PI.CntNotIntW
