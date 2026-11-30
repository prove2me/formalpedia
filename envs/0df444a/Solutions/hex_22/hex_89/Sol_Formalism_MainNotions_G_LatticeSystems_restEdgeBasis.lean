-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.restEdgeBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:02:18.502044+00:00
-- url     : https://prove2.me/submissions/3284aa11-0438-4321-8e0a-29fd8de9b8eb

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_f5.hex_0c.Thm_Formalism_MainNotions_G_LatticeSystems_lc_main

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
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution {p : ℕ} (G : GAtP p) (v : Fin G.P.nV) : RestEdgeBasis G v := by
  intro e he
  have hS := G.P.setting v
  have := hS.frac_alt
  exact lc_main p (G.P.n' v) G.P.r (G.P.m + 1) hS.p_unif hS.res_card (by have := hS.five_le; omega)
    (by have := hS.two_le; omega) e he
end Formalism.MainNotions.G.LatticeSystems
