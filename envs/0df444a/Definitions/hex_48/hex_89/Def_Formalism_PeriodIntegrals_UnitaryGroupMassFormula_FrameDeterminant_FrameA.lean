-- Prove2me | Definitions.hex_48.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_FrameA
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_FrameA
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:13:35.314365+00:00
-- url     : https://prove2.me/theorems/4889f6d1-d6c5-5b30-9f51-8121df2b97ee
-- title:
--   Frame A
-- statement:
--   Definitions and structural lemmas for Frame A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FrameDeterminant/FrameA.lean

import Mathlib
import Definitions.hex_b8.hex_97.Def_Formalism_PeriodIntegrals_TripleFrameDeterminant
import Definitions.hex_7d.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_LocalDet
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
namespace PI.FlagFrameDeterminants
open Formalism.MainNotions.S
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T T' : E}
end Gen
end PI.FlagFrameDeterminants


