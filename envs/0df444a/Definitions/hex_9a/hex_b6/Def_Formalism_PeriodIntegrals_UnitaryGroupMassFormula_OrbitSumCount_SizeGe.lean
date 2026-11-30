-- Prove2me | Definitions.hex_9a.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitSumCount_SizeGe
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitSumCount_SizeGe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:48:35.130503+00:00
-- url     : https://prove2.me/theorems/9ab69375-9f37-5cee-bd12-eec33b739f48
-- title:
--   Size Ge
-- statement:
--   Definitions and structural lemmas for Size Ge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitSumCount/SizeGe.lean

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_a1.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitSumCount_TauPlBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
namespace SumOrbCW
variable {D : D7}
end SumOrbCW
end


