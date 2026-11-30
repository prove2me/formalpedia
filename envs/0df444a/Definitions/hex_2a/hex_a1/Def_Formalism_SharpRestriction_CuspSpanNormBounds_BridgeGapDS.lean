-- Prove2me | Definitions.hex_2a.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeGapDS
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BridgeGapDS
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T06:06:17.886074+00:00
-- url     : https://prove2.me/theorems/2aa1e2a0-55f3-4b99-b847-d518524d6bad
-- title:
--   Bridge Gap DS
-- statement:
--   Definitions and structural lemmas for Bridge Gap DS, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeGapDS.lean

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.GapDS
open Formalism.MainNotions.PlaceDegreeData
def thrDS {n : ℕ} (ε : Fin n → Bool) : ℝ := (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) + 1
end Formalism.MainNotions.GapDS
end


