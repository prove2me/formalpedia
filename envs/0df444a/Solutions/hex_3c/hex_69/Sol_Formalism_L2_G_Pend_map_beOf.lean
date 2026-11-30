-- Prove2me | solution 1 for Formalism.L2.G.Pend.map_beOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:22:15.264904+00:00
-- url     : https://prove2.me/submissions/44f152f4-a9e9-4cb9-b913-d78251a457fb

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
variable (g)
variable {g}
namespace Formalism.L2.G.Pend
theorem _root_.solution {ep : ℂ_[p]} (h : BeRat g ep) : map (k0ToC p) (beOf g ep) = beC g ep := by
  unfold beOf
  rw [dif_pos h]
  exact h.choose_spec
end Formalism.L2.G.Pend
