-- Prove2me | Definitions.hex_5f.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdLift
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdLift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:57:58.086227+00:00
-- url     : https://prove2.me/theorems/5f13607c-fbd4-4588-9036-f2689a234772
-- title:
--   Id Lift
-- statement:
--   Definitions and structural lemmas for Id Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/IdLift.lean

import Definitions.hex_ee.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdLiftDef
import Definitions.hex_7c.hex_72.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LadjFrame
import Definitions.hex_97.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LTheta
import Definitions.hex_31.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LretrCancel
import Definitions.hex_d9.hex_9c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LisoSmulMem
import Definitions.hex_e0.hex_2a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LFrame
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
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals NumberField Module IsDedekindDomain
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {r : ℕ} {T : E}
end Gen
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.MainNotions.BridgeLemma
end


