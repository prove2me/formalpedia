-- Prove2me | Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T09:56:15.197439+00:00
-- url     : https://prove2.me/theorems/57f72cf4-c41a-50e6-810f-263e992a2727
-- title:
--   PShort Frame
-- statement:
--   Definitions and structural lemmas for PShort Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PShortFrame.lean

import Definitions.hex_12.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTMain
import Definitions.hex_b6.hex_0a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Gen
section Record
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Record
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


