-- Prove2me | Definitions.hex_d2.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RpAbsHolds
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RpAbsHolds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:32:07.575614+00:00
-- url     : https://prove2.me/theorems/d22c9b0a-f850-542a-b36e-6f04995dfb18
-- title:
--   Rp Abs Holds
-- statement:
--   Definitions and structural lemmas for Rp Abs Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/RpAbsHolds.lean

import Mathlib
import Definitions.hex_18.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_KapIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolStabS
open MeasureTheory Filter Finset PI.VolStabS.RPA
open scoped NNReal ENNReal
end PI.VolStabS


