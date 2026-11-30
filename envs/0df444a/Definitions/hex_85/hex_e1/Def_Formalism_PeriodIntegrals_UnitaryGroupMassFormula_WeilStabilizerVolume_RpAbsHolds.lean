-- Prove2me | Definitions.hex_85.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_RpAbsHolds
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_RpAbsHolds
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T01:22:28.358179+00:00
-- url     : https://prove2.me/theorems/85e1bdcd-3d43-4072-b840-549c4b3eb363
-- title:
--   Rp Abs Holds
-- statement:
--   Definitions and structural lemmas for Rp Abs Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeilStabilizerVolume/RpAbsHolds.lean

import Mathlib
import Definitions.hex_ae.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_KapIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolStabW
open MeasureTheory Filter Finset PI.VolStabW.RPA
open scoped NNReal ENNReal
end PI.VolStabW


