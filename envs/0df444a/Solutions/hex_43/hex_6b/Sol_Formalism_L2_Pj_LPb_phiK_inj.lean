-- Prove2me | solution 1 for Formalism.L2.Pj.LPb.phiK_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:31:59.56673+00:00
-- url     : https://prove2.me/submissions/a125ffb2-1141-40f6-a733-832c9a2edebf

import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Polynomial ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open Formalism.L2.Pj.LPb
variable (D : D7)
namespace Formalism.L2.Pj.LPb
theorem _root_.solution : Function.Injective (phiK D) := by
  intro a b h
  apply IsFractionRing.injective (𝓞 D.host.K) D.host.K
  exact (RingHom.injective (D.host.K.val.toRingHom)) h
end Formalism.L2.Pj.LPb
