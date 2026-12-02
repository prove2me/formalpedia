-- Prove2me | Definitions.hex_74.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieReadSS
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_TieReadSS
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T13:22:50.376152+00:00
-- url     : https://prove2.me/theorems/74dde4cf-3098-5ddd-b302-2a57849efca7
-- title:
--   Tie Read SS
-- statement:
--   Definitions and structural lemmas for Tie Read SS, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/TieReadSS.lean

import Definitions.hex_bf.hex_53.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpA
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
variable {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j)
end Formalism.L2.Pj


