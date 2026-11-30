-- Prove2me | Definitions.hex_25.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_DdSNeZero
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_DdSNeZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:54:56.915278+00:00
-- url     : https://prove2.me/theorems/252d32d0-e025-4be2-80ca-bef51c6dae99
-- title:
--   Dd SNe Zero
-- statement:
--   Definitions and structural lemmas for Dd SNe Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FrameDeterminant/DdSNeZero.lean

import Mathlib
import Definitions.hex_13.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_FrameB
import Definitions.hex_fe.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_DetOfFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
namespace PI.TripleFrameDeterminant.W
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.IsoDetDefs PI.FlagFrameDeterminants
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end PI.TripleFrameDeterminant.W


