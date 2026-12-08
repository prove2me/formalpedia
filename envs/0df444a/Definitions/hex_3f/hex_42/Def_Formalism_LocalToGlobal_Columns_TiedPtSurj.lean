-- Prove2me | Definitions.hex_3f.hex_42.Def_Formalism_LocalToGlobal_Columns_TiedPtSurj
-- name    : Formalism_LocalToGlobal_Columns_TiedPtSurj
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T04:15:56.130936+00:00
-- url     : https://prove2.me/theorems/3f42d35a-90f2-5a95-abb0-4df7e79d3d61
-- title:
--   Tied Pt Surj
-- statement:
--   Definitions and structural lemmas for Tied Pt Surj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedPtSurj.lean

import Definitions.hex_86.hex_a6.Def_Formalism_LocalToGlobal_Columns_TiedXp
import Definitions.hex_a3.hex_25.Def_Formalism_LocalToGlobal_Columns_InputsGenus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.Col


