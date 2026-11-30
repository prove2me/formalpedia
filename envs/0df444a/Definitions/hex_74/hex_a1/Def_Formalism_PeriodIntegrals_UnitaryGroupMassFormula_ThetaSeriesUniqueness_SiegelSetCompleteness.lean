-- Prove2me | Definitions.hex_74.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesUniqueness_SiegelSetCompleteness
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesUniqueness_SiegelSetCompleteness
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T02:28:13.680518+00:00
-- url     : https://prove2.me/theorems/74a1e23f-c2d2-46a2-a266-bfc388f10ba7
-- title:
--   Siegel Set Completeness
-- statement:
--   Definitions and structural lemmas for Siegel Set Completeness, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ThetaSeriesUniqueness/SiegelSetCompleteness.lean

import Definitions.hex_2a.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesUniqueness_Complete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.SSU
open Complex Filter Topology
end PI.SSU


