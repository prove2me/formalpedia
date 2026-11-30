-- Prove2me | Definitions.hex_b7.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtMain
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_RealPtMain
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T21:16:48.040321+00:00
-- url     : https://prove2.me/theorems/b71b2a94-dec9-59cb-8fd7-1fbe950d1dc0
-- title:
--   Real Pt Main
-- statement:
--   Definitions and structural lemmas for Real Pt Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RealPtMain.lean

import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_43.hex_0d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ModelAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {D : D7} {T : Top D}
end Formalism.L2.Pj


