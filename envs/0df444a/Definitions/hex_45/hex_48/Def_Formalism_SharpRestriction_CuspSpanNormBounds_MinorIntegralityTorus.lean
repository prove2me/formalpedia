-- Prove2me | Definitions.hex_45.hex_48.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MinorIntegralityTorus
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_MinorIntegralityTorus
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T22:30:53.192833+00:00
-- url     : https://prove2.me/theorems/4548a6d5-2230-5025-a3fa-70928c555bb4
-- title:
--   Minor Integrality Torus
-- statement:
--   Definitions and structural lemmas for Minor Integrality Torus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/MinorIntegralityTorus.lean

import Definitions.hex_07.hex_3e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoMinorIntegrality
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
namespace Formalism.MainNotions.MinorIntegralityTorus
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Fr
variable (D : D7)
end Fr
end Formalism.MainNotions.MinorIntegralityTorus
end


