-- Prove2me | Definitions.hex_dd.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_HTSpanLeft
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_HTSpanLeft
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T18:59:11.476181+00:00
-- url     : https://prove2.me/theorems/dd87149c-ce90-518e-bbe0-b9e3a7aad04b
-- title:
--   HTSpan Left
-- statement:
--   Definitions and structural lemmas for HTSpan Left, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/HTSpanLeft.lean

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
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
namespace Formalism.L2.SG.Pf.RelativeIndexFlags
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
variable (Λ : Submodule (𝓞 E) S.V)
variable {Λ}
variable {r : ℕ}
end Gen
end Formalism.L2.SG.Pf.RelativeIndexFlags


