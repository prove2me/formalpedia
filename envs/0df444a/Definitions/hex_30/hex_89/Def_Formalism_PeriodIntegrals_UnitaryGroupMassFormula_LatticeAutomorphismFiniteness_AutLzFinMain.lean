-- Prove2me | Definitions.hex_30.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismFiniteness_AutLzFinMain
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismFiniteness_AutLzFinMain
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:26:30.376345+00:00
-- url     : https://prove2.me/theorems/30890ce0-6c4e-5478-9c93-ec0d927f588b
-- title:
--   Aut Lz Fin Main
-- statement:
--   Definitions and structural lemmas for Aut Lz Fin Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeAutomorphismFiniteness/AutLzFinMain.lean

import Mathlib
import Definitions.hex_46.hex_94.Def_Formalism_PeriodIntegrals_AutLzFinite
import Definitions.hex_de.hex_69.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismFiniteness_IndSetFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.AutLzFinite.SlopeTestRemainingChoices
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end PI.AutLzFinite.SlopeTestRemainingChoices


