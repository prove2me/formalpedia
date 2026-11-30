-- Prove2me | Definitions.hex_e0.hex_2a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LFrame
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LFrame
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:37:34.050245+00:00
-- url     : https://prove2.me/theorems/e02aa2f2-b455-592e-88c8-8078b6b397c0
-- title:
--   LFrame
-- statement:
--   Definitions and structural lemmas for LFrame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/LFrame.lean

import Definitions.hex_ee.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdLiftDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
section
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
end
end Formalism.MainNotions.BridgeLemma
end


