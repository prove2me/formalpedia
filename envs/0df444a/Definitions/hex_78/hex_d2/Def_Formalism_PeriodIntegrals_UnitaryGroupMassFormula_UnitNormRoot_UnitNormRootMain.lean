-- Prove2me | Definitions.hex_78.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitNormRoot_UnitNormRootMain
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitNormRoot_UnitNormRootMain
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:13:39.634827+00:00
-- url     : https://prove2.me/theorems/78d20b16-6ffd-4c62-bb71-3cefd5ea729d
-- title:
--   Unit Norm Root Main
-- statement:
--   Definitions and structural lemmas for Unit Norm Root Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitNormRoot/UnitNormRootMain.lean

import Mathlib
import Definitions.hex_0a.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_IdCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.UnitNormRootW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end PI.UnitNormRootW


