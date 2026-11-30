-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.ja_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:33:48.679308+00:00
-- url     : https://prove2.me/submissions/124cdc0f-2341-4a7f-acd5-e37c023e01de

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems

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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (Hv : G.P.Tup → Submodule G.O G.P.Xsp) {F : G.Fn} (hF : F ∈ G.funMod Hv)
    (i : G.comp) (L : G.P.Tup) (hL : G.P.IsLatTup L) : F i L ∈ Hv L := by
  have h1 := (hF i (Set.mem_univ i)).1.1
  have h2 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h1 L) hL
  exact h2
end Formalism.MainNotions.G.LatticeSystems
