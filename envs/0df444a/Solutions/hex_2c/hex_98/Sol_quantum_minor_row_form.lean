-- Prove2me | solution 1 for quantum_minor_row_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:33:55.771813+00:00
-- url     : https://prove2.me/submissions/87528612-fb08-4d88-884e-0beed7a37be7

import Definitions.hex_aa.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowFormPermutationSplit_DoubleRowDecreasing
import Definitions.hex_6f.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowFormPermutationSplit_DoubleRowIncreasing
import Definitions.hex_27.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowFormPermutationSplit_PermutedRowProductSplit
import Definitions.hex_6e.hex_ea.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmRowForm
import Theorems.hex_7d.hex_b3.Thm_PI_UnitaryGroupMassFormula_QmRowForm_double_row_decreasing
import Theorems.hex_a0.hex_af.Thm_PI_UnitaryGroupMassFormula_QmRowForm_double_row_increasing
import Theorems.hex_bc.hex_e8.Thm_PI_UnitaryGroupMassFormula_QmRowForm_double_row_permutation
import Theorems.hex_c4.hex_11.Thm_PI_UnitaryGroupMassFormula_QmRowForm_qmRowForm_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.QmRowForm :=
  PI.UnitaryGroupMassFormula.QmRowForm.qmRowForm_of PI.UnitaryGroupMassFormula.QmRowForm.double_row_decreasing PI.UnitaryGroupMassFormula.QmRowForm.double_row_increasing
    PI.UnitaryGroupMassFormula.QmRowForm.double_row_permutation
