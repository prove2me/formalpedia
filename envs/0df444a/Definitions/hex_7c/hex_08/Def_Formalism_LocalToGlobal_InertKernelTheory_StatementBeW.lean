-- Prove2me | Definitions.hex_7c.hex_08.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementBeW
-- name    : Formalism_LocalToGlobal_InertKernelTheory_StatementBeW
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T10:06:33.193564+00:00
-- url     : https://prove2.me/theorems/7c08fabc-ccfe-5606-91f7-757e3f4a4af9
-- title:
--   Statement Be W
-- statement:
--   Definitions and structural lemmas for Statement Be W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/StatementBeW.lean

import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.L2.KerInert
open Formalism.BasicNotions
def BeWInert : Prop := ∀ D : D7, Formalism.MainNotions.GL3Theta.beW D
end Formalism.L2.KerInert


