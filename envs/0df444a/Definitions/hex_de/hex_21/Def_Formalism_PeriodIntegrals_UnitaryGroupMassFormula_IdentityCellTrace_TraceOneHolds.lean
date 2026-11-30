-- Prove2me | Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T10:44:47.863688+00:00
-- url     : https://prove2.me/theorems/de2189bd-5446-54bf-b8d6-2c3b0eaadb92
-- title:
--   Trace One Holds
-- statement:
--   Definitions and structural lemmas for Trace One Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IdentityCellTrace/TraceOneHolds.lean

import Mathlib
import Definitions.hex_55.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TermIdIffInSOf
import Definitions.hex_8e.hex_cf.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CMTraceOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
namespace PI.UnitaryGroupMassFormula.IdCellInSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end PI.UnitaryGroupMassFormula.IdCellInSW


