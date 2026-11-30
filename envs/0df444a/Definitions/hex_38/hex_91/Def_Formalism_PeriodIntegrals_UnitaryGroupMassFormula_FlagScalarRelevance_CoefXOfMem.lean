-- Prove2me | Definitions.hex_38.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CoefXOfMem
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CoefXOfMem
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T19:00:16.768018+00:00
-- url     : https://prove2.me/theorems/3891bb21-606f-45b4-a321-b1dd0dae4ec5
-- title:
--   Coef XOf Mem
-- statement:
--   Definitions and structural lemmas for Coef XOf Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/CoefXOfMem.lean

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.FRS
open NumberField Formalism.BasicNotions Formalism.MainNotions.S
section Local
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
end Local
end PI.FRS


