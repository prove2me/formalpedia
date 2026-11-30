-- Prove2me | solution 1 for gradedOscillatorProperty
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T07:26:06.096339+00:00
-- url     : https://prove2.me/submissions/23a99b7b-b1a0-4a9b-a45d-e2b781af4e3b

import Mathlib
import Definitions.hex_f4.hex_a0.Def_Formalism_PeriodIntegrals_JointBlockShapes_MinusPart
import Definitions.hex_46.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockRaisingLowering_GradedOscillatorPropertyOf
import Definitions.hex_e5.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockRaisingLowering_KroneckerMapOneRightNeZero
import Definitions.hex_ee.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockRaisingLowering_BlockDiagonalPreservesDegree
import Definitions.hex_7e.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockRaisingLowering_FockInnerEqSumRight
import Definitions.hex_f7.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockRaisingLowering_RaisingLoweringSplit
import Definitions.hex_39.hex_50.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FockRaiseLow
import Theorems.hex_60.hex_eb.Thm_FockRL_adjStep_of
import Theorems.hex_63.hex_d5.Thm_FockRL_blockDiagonalPreservesDegree
import Theorems.hex_1f.hex_62.Thm_FockRL_gradedOscillatorProperty_of
import Theorems.hex_b8.hex_92.Thm_FockRL_kroneckerProperties
import Theorems.hex_58.hex_72.Thm_FockRL_pcStep_of
import Theorems.hex_6a.hex_8a.Thm_FockRaiseLowGrade_raisingLoweringSplit
import Theorems.hex_fb.hex_16.Thm_FockRaiseLowInner_fischerConjLinearLeft
import Theorems.hex_4e.hex_f8.Thm_FockRaiseLowInner_fischerLinearRight
import Theorems.hex_8b.hex_82.Thm_FockRaiseLowInner_fischerXAdjoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : FockH1Action.H1 :=
  FockRL.gradedOscillatorProperty_of FockRL.blockDiagonalPreservesDegree
    (FockRL.pcStep_of FockRaiseLowGrade.raisingLoweringSplit)
    (FockRL.adjStep_of FockRaiseLowGrade.raisingLoweringSplit FockRaiseLowInner.fischerConjLinearLeft
      FockRaiseLowInner.fischerLinearRight FockRaiseLowInner.fischerXAdjoint)
    FockRL.kroneckerProperties
