-- Prove2me | Definitions.hex_ad.hex_73.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeDiv
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_CrudeDiv
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T13:36:59.673924+00:00
-- url     : https://prove2.me/theorems/ad7399d2-1a9e-4236-99cf-77b380d74488
-- title:
--   Crude Div
-- statement:
--   Definitions and structural lemmas for Crude Div, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CrudeDiv.lean

import Definitions.hex_52.hex_3f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj.Crude
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {k : Type} [CommRing k] {d n : ℕ}
end Formalism.L2.Pj.Crude


