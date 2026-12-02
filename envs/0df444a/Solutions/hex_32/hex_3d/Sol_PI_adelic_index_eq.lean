-- Prove2me | solution 1 for PI.adelic_index_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:16:56.353307+00:00
-- url     : https://prove2.me/submissions/e6a2ba46-5ddd-4507-99dc-4cce67a5bc89

import Definitions.hex_3a.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_IndexEqOfTraceInt
import Definitions.hex_bf.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_InertPowD
import Definitions.hex_82.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdIndexEq
import Theorems.hex_5f.hex_35.Thm_P2M_PI_UnitaryGroupMassFormula_AdIndexEq_trace_integral__5d3ee3114f2e
import Theorems.hex_fe.hex_ef.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_indexEq_of_traceInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI
namespace PI
theorem _root_.solution : PI.AdIndexEq.IndexEq :=
  PI.UnitaryGroupMassFormula.AdIndexEq.indexEq_of_traceInt PI.UnitaryGroupMassFormula.AdIndexEq.trace_integral'
end PI
