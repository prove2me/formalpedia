-- Prove2me | Definitions.hex_2d.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagClassConstancy_FlagOfInSFRight
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagClassConstancy_FlagOfInSFRight
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T06:27:06.834364+00:00
-- url     : https://prove2.me/theorems/2d41e156-d03c-5d4b-94e7-b7ac3a91fd78
-- title:
--   Flag Of In SFRight
-- statement:
--   Definitions and structural lemmas for Flag Of In SFRight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagClassConstancy/FlagOfInSFRight.lean

import Mathlib
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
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
namespace PI.InSClassConstW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
end Gen
end PI.InSClassConstW


