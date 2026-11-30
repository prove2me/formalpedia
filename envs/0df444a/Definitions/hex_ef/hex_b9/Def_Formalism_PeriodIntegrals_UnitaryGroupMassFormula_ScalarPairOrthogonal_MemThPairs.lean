-- Prove2me | Definitions.hex_ef.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_MemThPairs
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_MemThPairs
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T07:17:10.702079+00:00
-- url     : https://prove2.me/theorems/efb916e5-a730-4130-93b2-9d483b114328
-- title:
--   Mem Th Pairs
-- statement:
--   Definitions and structural lemmas for Mem Th Pairs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarPairOrthogonal/MemThPairs.lean

import Mathlib
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace PI.ScalarPairDr.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E]
section Core
variable {S : HSpace E} (Λ : Submodule (𝓞 E) S.V) {r : ℕ} {T T' : E}
end Core
end PI.ScalarPairDr.W


