-- Prove2me | solution 1 for Formalism.L2.G.Pend.thOf_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:11:13.668651+00:00
-- url     : https://prove2.me/submissions/ca262544-b644-4ccd-8c84-95c243af2192

import Definitions.hex_f9.hex_87.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSq
import Definitions.hex_1a.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionToCpAlgebraMap
import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open MvPowerSeries Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p : ℕ} [Fact p.Prime] (g : G1 p)
variable {g}
namespace Formalism.L2.G.Pend
theorem _root_.solution (h : LTIso g) :
    PowerSeries.subst (PowerSeries.map (wToC p) (thOf h)) (PowerSeries.map (k0ToC p) (Formalism.MainNotions.FormalGroupSystem.logF p)) =
      PowerSeries.C (wToC p (epOf h : WW p)) * g.l := h.choose_spec.choose_spec.2.2
end Formalism.L2.G.Pend
