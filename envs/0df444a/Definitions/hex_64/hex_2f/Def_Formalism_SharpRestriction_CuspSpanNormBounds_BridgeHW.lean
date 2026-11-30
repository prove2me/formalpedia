-- Prove2me | Definitions.hex_64.hex_2f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeHW
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BridgeHW
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:48:31.439185+00:00
-- url     : https://prove2.me/theorems/642f8990-8624-5642-803c-f3766232f086
-- title:
--   Bridge HW
-- statement:
--   Definitions and structural lemmas for Bridge HW, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeHW.lean

import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeHW
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
variable {eps : ℝ} (Fm : FamP eps)
end Formalism.MainNotions.BridgeHW
end


