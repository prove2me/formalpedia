-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.restLocD_of_edgeBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:16:54.638304+00:00
-- url     : https://prove2.me/submissions/68650b6b-1b16-43a1-8bca-e0e6ccc9b0a7

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_cc.hex_93.Thm_Formalism_MainNotions_G_LatticeSystems_la_H_le_V
import Theorems.hex_76.hex_32.Thm_Formalism_MainNotions_G_LatticeSystems_la_reflexive
import Theorems.hex_47.hex_c4.Thm_Formalism_MainNotions_G_LatticeSystems_lb_H_le_Re
import Theorems.hex_22.hex_48.Thm_P2M_Formalism_MainNotions_G_LatticeSystems_lb_Hdual_le_Re__bd5b1cbc140e
import Theorems.hex_d8.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_lb_edgeLat_of_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (hB : RestEdgeBasis G v) : RestLocD G v :=
  fun Lv hLv => ⟨la_H_le_V G v Lv hLv,
    fun e he hs => hs ▸ lb_H_le_Re G v (lb_edgeLat_of_basis G v hB) e he,
    fun e he ht => ht ▸ lb_Hdual_le_Re' G v (lb_edgeLat_of_basis G v hB) e he,
    la_reflexive G v Lv hLv⟩
end Formalism.MainNotions.G.LatticeSystems
