-- Prove2me | Definitions.hex_07.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenSpecSep
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_GenSpecSep
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T22:02:28.585154+00:00
-- url     : https://prove2.me/theorems/07c450aa-cad5-53ab-8d43-95f6c99624e1
-- title:
--   Gen Spec Sep
-- statement:
--   Definitions and structural lemmas for Gen Spec Sep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/GenSpecSep.lean

import Definitions.hex_03.hex_5e.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenSpecCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
end Formalism.L2.Pj


