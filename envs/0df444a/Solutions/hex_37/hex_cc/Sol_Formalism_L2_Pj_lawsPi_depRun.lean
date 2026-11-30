-- Prove2me | solution 1 for Formalism.L2.Pj.lawsPi_depRun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:17:08.690002+00:00
-- url     : https://prove2.me/submissions/e47a0b0f-19f1-47cd-9e2c-4aa2f8a12907

import Definitions.hex_da.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepLaws
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA
import Theorems.hex_37.hex_85.Thm_Formalism_L2_Pj_piHalf_depDataOf
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Pj_piSplit_depDataOf
import Theorems.hex_04.hex_d2.Thm_Formalism_L2_Pj_tPos_depDataOf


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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution [StarRing (𝓞 D.host.E)] {T : Core D} (h : LawsM T) (EX : ErrX D) (Tn : ℕ+) (vd : ℕ → ℝ) (wL wF ka : ∀ j, WeightFamilies.Wt D j)
    (hn : ∀ j, InR D j → 2 * D.R.f * D.R.r ≤ (wL j).n) : LawsPi T (depRun T EX Tn vd wL wF ka) where
  page := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  tPos := tPos_depDataOf ..
  sm := rfl
  wts j hj := ⟨(dom_wtA (wL j)).1, hn j hj⟩
  piSplit := piSplit_depDataOf ..
  piHalf := piHalf_depDataOf _ _ _ _ _ _ _ _ _ h
end Formalism.L2.Pj
