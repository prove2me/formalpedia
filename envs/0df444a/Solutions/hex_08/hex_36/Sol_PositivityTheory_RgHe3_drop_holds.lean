-- Prove2me | solution 1 for PositivityTheory.RgHe3.drop_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:50:51.987962+00:00
-- url     : https://prove2.me/submissions/9f1c1e56-63cb-46b4-9da7-63a3a7f1824f

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_27.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_KhwLowKSubRootEqZero
import Definitions.hex_06.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RhoAbsoluteBounds_AbsRhoCLe
import Theorems.hex_51.hex_42.Thm_PositivityTheory_RgHe3_DropRoots_abs_rhoC_le
import Theorems.hex_94.hex_0b.Thm_PositivityTheory_RgHe3_DropRoots_dot_root
import Theorems.hex_80.hex_21.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_nsq_sub__a7aa378eee5a
import Theorems.hex_e5.hex_bc.Thm_P2M_RH_ReciprocityTheory_ChartRestriction_DS_nsq_root_da10e168d3dff856


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.RgHe3.DropRoots
namespace PositivityTheory.RgHe3
theorem _root_.solution : Drop := by
  intro n ε L a b hab
  unfold casValK
  have e : L - root a b + rhoC ε = (L + rhoC ε) - root a b := by
    funext c; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [e, nsq_sub', nsq_root hab, dot_root _ hab]
  have h1 := abs_rhoC_le ε a
  have h2 := abs_rhoC_le ε b
  simp only [Pi.add_apply]
  rw [abs_le] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]
end PositivityTheory.RgHe3
