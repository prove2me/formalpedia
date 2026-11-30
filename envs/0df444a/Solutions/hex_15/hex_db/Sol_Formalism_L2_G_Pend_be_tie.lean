-- Prove2me | solution 1 for Formalism.L2.G.Pend.be_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:46:26.31735+00:00
-- url     : https://prove2.me/submissions/a4e8cbd0-5546-4d27-9750-91d0a9f8fbbb

import Definitions.hex_f9.hex_87.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSq
import Definitions.hex_1a.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionToCpAlgebraMap
import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Theorems.hex_1e.hex_62.Thm_Formalism_L2_G_Pend_beC_tie
import Theorems.hex_3c.hex_69.Thm_Formalism_L2_G_Pend_map_beOf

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
variable (g)
variable {g}
namespace Formalism.L2.G.Pend
theorem _root_.solution (hOk : g.Ok) {ep : ℂ_[p]} (hep : ep ≠ 0) (h : BeRat g ep) :
    subst ![C ep * g.lg (X (0 : Fin 2)), C ep * g.lg (X (1 : Fin 2))] (map (k0ToC p) (beOf g ep)) =
      g.be (X (0 : Fin 2)) (X (1 : Fin 2)) := by
  rw [map_beOf h]
  exact beC_tie g hOk.2.2.1 hOk.2.2.2 hep
end Formalism.L2.G.Pend
