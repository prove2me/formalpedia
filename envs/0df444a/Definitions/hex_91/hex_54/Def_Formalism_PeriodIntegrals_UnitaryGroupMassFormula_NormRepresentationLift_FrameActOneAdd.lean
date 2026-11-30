-- Prove2me | Definitions.hex_91.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_FrameActOneAdd
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_FrameActOneAdd
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T16:00:02.279835+00:00
-- url     : https://prove2.me/theorems/915408c8-1032-5f39-9204-13d9511344c3
-- title:
--   Frame Act One Add
-- statement:
--   Definitions and structural lemmas for Frame Act One Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/FrameActOneAdd.lean

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_f0.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ActsByFrameAct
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
end PI.NRL


