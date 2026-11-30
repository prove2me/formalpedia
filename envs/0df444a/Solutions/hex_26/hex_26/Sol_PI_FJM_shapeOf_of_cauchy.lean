-- Prove2me | solution 1 for PI.FJM.shapeOf_of_cauchy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:29:23.918593+00:00
-- url     : https://prove2.me/submissions/eb88ab41-a982-48e3-b4cf-416ecefec843

import Definitions.hex_78.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_ShapeFromFacts
import Definitions.hex_90.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_VarsZeroOfSupported
import Definitions.hex_8f.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_IsBlockHighestWeight
import Definitions.hex_7f.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_MinDeg
import Definitions.hex_9b.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_ShapeProdVarMatNeZero
import Definitions.hex_2e.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_ExistFin
import Definitions.hex_a2.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_LoweringPartRightActionInlInr
import Definitions.hex_26.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_FockJointMultOfCauchy
import Theorems.hex_0a.hex_c9.Thm_PI_FJM_minHyp_of_mem
import Theorems.hex_12.hex_69.Thm_PI_FJMA_line_of
import Theorems.hex_3f.hex_ee.Thm_PI_FJMS_cover_by_blocks
import Theorems.hex_0a.hex_0d.Thm_PI_FJMS_hypothesis_first_cover
import Theorems.hex_4e.hex_27.Thm_PI_FJMS_hypothesis_fourth_cover
import Theorems.hex_ab.hex_f3.Thm_PI_FJMS_hypothesis_second_cover
import Theorems.hex_5c.hex_27.Thm_PI_FJMS_hypothesis_third_cover
import Theorems.hex_bf.hex_a5.Thm_PI_FJMS_intFacts_of
import Theorems.hex_ab.hex_3c.Thm_PI_FJMS_segs_of
import Theorems.hex_53.hex_f8.Thm_PI_FJM_shape_from_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix FockH1Action MvPolynomial
open PI PI.FJM
namespace PI.FJM
theorem _root_.solution (hC : CauchyHW) : ShapeOf := by
  intro p q r s μ μ' P hP h0
  have hM := minHyp_of_mem hP h0
  exact shape_from_facts p q r s μ μ'
    (PI.FJMA.line_of hC PI.FJMS.hypothesis_first_cover PI.FJMS.hypothesis_second_cover PI.FJMS.hypothesis_third_cover PI.FJMS.hypothesis_fourth_cover
      PI.FJMS.cover_by_blocks p q r s μ μ' P hM).1
    (PI.FJMS.segs_of hM) (PI.FJMS.intFacts_of hM)
end PI.FJM
