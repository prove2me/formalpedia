-- Prove2me | Definitions.hex_e1.hex_f3.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneCusp
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_OneCusp
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T19:49:02.17262+00:00
-- url     : https://prove2.me/theorems/e1f36bcc-f37e-5576-8e23-2b6d395913cc
-- title:
--   One Cusp
-- statement:
--   Definitions and structural lemmas for One Cusp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/OneCusp.lean

import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open scoped ComplexConjugate
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} (Xo : Moduli Dw l) (c : Coeff l)
end
variable {D : D7} {T : Core D}
end Formalism.L2.Pj


