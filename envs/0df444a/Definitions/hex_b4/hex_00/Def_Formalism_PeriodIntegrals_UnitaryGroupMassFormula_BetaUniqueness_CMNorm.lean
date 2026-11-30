-- Prove2me | Definitions.hex_b4.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_CMNorm
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_CMNorm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T18:23:51.041859+00:00
-- url     : https://prove2.me/theorems/b4008386-e826-4dff-b2cb-0ee407b47c75
-- title:
--   CMNorm
-- statement:
--   Definitions and structural lemmas for CMNorm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/CMNorm.lean

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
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
namespace PI.UnitaryGroupMassFormula.BetaLUniq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end PI.UnitaryGroupMassFormula.BetaLUniq


