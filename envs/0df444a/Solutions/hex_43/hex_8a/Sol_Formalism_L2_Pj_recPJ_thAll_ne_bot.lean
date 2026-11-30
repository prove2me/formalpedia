-- Prove2me | solution 1 for Formalism.L2.Pj.recPJ_thAll_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:47:20.901025+00:00
-- url     : https://prove2.me/submissions/fc7b61a0-f027-4f04-bf23-3e30c823ff77

import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
import Theorems.hex_94.hex_28.Thm_Formalism_L2_Pj_spanIn_ne_bot
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA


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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
variable {D : D7}
variable (T : Top D)
variable {T} (h : LawsP T)
namespace Formalism.L2.Pj
theorem _root_.solution (j : ℕ) (hj : InR D j) (hm' : j < D.R.m) (w : WeightFamilies.Wt D j) (hn : 0 < w.n)
    (hr : (T.Q.Dw j).p + (T.Q.Dw j).q ≤ w.n) (hD : DF (T.Q.Dw j) (wtA w) + 2 ≤ T.Q.l.M)
    (hl : LastPos (T.Q.Dw j) (wtA w)) (hP : ∃ P ∈ harmA (Dw := T.Q.Dw j) T.Q.c (wtA w) w.n, P ≠ 0) :
    (recPJ h j hj).thAll w ≠ ⊥ := by
  obtain ⟨f, hf, hf0⟩ := h.thNe j hj.1 hm' _ _ (dom_wtA w) hn hr hD hP
  have hc : f ∈ cutR T.C j w := by
    rw [cutR_eq T.C hj]; exact h.thCusp j hj _ _ (dom_wtA w) hl f hf
  exact spanIn_ne_bot T.C j w hf hc hf0
end Formalism.L2.Pj
