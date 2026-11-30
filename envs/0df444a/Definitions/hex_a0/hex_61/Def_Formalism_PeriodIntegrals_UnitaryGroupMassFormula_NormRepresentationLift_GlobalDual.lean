-- Prove2me | Definitions.hex_a0.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_GlobalDual
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_GlobalDual
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T16:19:05.261477+00:00
-- url     : https://prove2.me/theorems/a061e246-3205-522a-a317-c1a71bf9e087
-- title:
--   Global Dual
-- statement:
--   Definitions and structural lemmas for Global Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/GlobalDual.lean

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_48.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ResidueOnto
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
namespace PI.NRL
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
end PI.NRL


