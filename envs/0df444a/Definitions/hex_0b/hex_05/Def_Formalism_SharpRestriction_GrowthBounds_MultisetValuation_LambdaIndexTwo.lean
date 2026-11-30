-- Prove2me | Definitions.hex_0b.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LambdaIndexTwo
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LambdaIndexTwo
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:02:14.109058+00:00
-- url     : https://prove2.me/theorems/0b05b383-00d3-5fdd-9876-3befe4d098c7
-- title:
--   Lambda Index Two
-- statement:
--   Definitions and structural lemmas for Lambda Index Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/LambdaIndexTwo.lean

import Definitions.hex_36.hex_ba.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StmtNumEOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
section Local
variable {p : ℕ} {G : Formalism.MainNotions.G.GAtP p} (Fl : Formalism.MainNotions.G.Fills G) (v : Fin G.P.nV)
end Local
end Formalism.MainNotions.FormalGroupSystem.Pf


