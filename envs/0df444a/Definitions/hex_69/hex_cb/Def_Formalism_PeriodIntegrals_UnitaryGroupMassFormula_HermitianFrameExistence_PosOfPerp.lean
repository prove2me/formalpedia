-- Prove2me | Definitions.hex_69.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianFrameExistence_PosOfPerp
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianFrameExistence_PosOfPerp
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-24T12:55:36.869388+00:00
-- url     : https://prove2.me/theorems/69cb5ae4-9813-4d7f-9320-8f920a99641a
-- title:
--   Pos Of Perp
-- statement:
--   Definitions and structural lemmas for Pos Of Perp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianFrameExistence/PosOfPerp.lean

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_PeriodIntegrals_ScPiExists
import Definitions.hex_80.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianFrameExistence_HJSumSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace PI.ScPiFrameW
open PI.ScPiExists
variable {n : ℕ}
end PI.ScPiFrameW


