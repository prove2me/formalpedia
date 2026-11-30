-- Prove2me | Definitions.hex_ea.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductBounds
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_GramProductBounds
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:56:09.632407+00:00
-- url     : https://prove2.me/theorems/eacbb0ef-da8c-5700-90dc-c796f46d3f04
-- title:
--   Gram Product Bounds
-- statement:
--   Definitions and structural lemmas for Gram Product Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductBounds.lean

import Definitions.hex_6a.hex_c0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_InertPrimesSquareNormOfGeneral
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
namespace Formalism.MainNotions.GramProductBounds
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Minors
variable {K : Type} [Field K]
end Minors
section Class
variable (D : D7) (u u' : D.what₂.Word)
end Class
end Formalism.MainNotions.GramProductBounds
end


