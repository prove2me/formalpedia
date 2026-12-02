-- Prove2me | solution 1 for quantum_w_big_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:14:02.512326+00:00
-- url     : https://prove2.me/submissions/622b1857-7d78-464a-8433-eddff943fc5c

import Mathlib
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_da.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylCellRange_ReflectionMultiplicationOnBigCell
import Definitions.hex_a4.hex_34.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnWCell
import Theorems.hex_19.hex_3e.Thm_PI_QnWCellW_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : Formalism.FourierDecayAlt.Q.WCellBigCell :=
  fun k r c μ => PI.QnWCellW.main k r c μ
