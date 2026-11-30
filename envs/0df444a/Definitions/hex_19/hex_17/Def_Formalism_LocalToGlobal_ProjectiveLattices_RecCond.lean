-- Prove2me | Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_RecCond
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:40:33.874874+00:00
-- url     : https://prove2.me/theorems/1917aac7-8f7e-576a-8682-6e859a53b285
-- title:
--   Rec Cond
-- statement:
--   Definitions and structural lemmas for Rec Cond, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RecCond.lean

import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.L2.Pj
open Formalism.BasicNotions
def OKPsi (D : D7) : Prop := ∀ Q : Par D, Q.Pins → ∀ j, InR D j → KPsiIn (Dw := Q.Dw j) Q.c
end Formalism.L2.Pj


