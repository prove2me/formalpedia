-- Prove2me | Definitions.hex_c4.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SplitRowOf
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SplitRowOf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:24:54.506071+00:00
-- url     : https://prove2.me/theorems/c4a1891e-71ed-5152-b073-eed2e6e547ae
-- title:
--   Split Row Of
-- statement:
--   Definitions and structural lemmas for Split Row Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SesquilinearRowSplitting/SplitRowOf.lean

import Mathlib
import Definitions.hex_bd.hex_49.Def_Formalism_PeriodIntegrals_SplitRow
import Definitions.hex_e0.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace PI.SRW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end PI.SRW


