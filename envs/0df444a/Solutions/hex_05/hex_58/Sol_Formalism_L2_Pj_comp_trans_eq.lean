-- Prove2me | solution 1 for Formalism.L2.Pj.comp_trans_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:02:55.335142+00:00
-- url     : https://prove2.me/submissions/5b4759e5-d649-40d6-942e-12b030d31582

import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_MapRingEquivTransApply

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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution {K K' K'' : Type} [Field K] [Field K'] [Field K''] (e : K ≃+* K') (e' : K' ≃+* K'')
    (σ : K'' →+* ℂ) : (σ.comp e'.toRingHom).comp e.toRingHom = σ.comp (e.trans e').toRingHom :=
  RingHom.ext fun _ => rfl
end Formalism.L2.Pj
