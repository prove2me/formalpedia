-- Prove2me | solution 1 for Formalism.L2.Pj.LocView.latticeRank_eq_finrank_of_linearEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:43:42.020443+00:00
-- url     : https://prove2.me/submissions/15c68ce2-dbbb-49ea-953c-a979ac9ec3d6

import Definitions.hex_48.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_ResChPrime
import Definitions.hex_89.hex_0a.Def_Formalism_LocalToGlobal_ProjectiveLattices_PhiSetPullSub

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
open Formalism.BasicNotions Formalism.MainNotions NumberField
open Formalism.L2.Pj.LocView
variable {D : D7} {r j p : ℕ} (L : ModuliIntegralCharts.Loc D r j p) {Z : L.Mdl} (y : L.Pt Z) {Y' : Type} [AddCommGroup Y']
  [Module (𝓞 D.host.E) Y']
namespace Formalism.L2.Pj.LocView
theorem _root_.solution (e : L.Ylat y ≃ₗ[𝓞 D.host.E] Y') : L.dP y = Module.finrank ℤ Y' :=
  e.toAddEquiv.toIntLinearEquiv.finrank_eq
end Formalism.L2.Pj.LocView
