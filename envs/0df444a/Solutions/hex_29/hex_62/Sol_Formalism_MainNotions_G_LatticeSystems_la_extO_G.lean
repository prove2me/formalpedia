-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.la_extO_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:10:31.416641+00:00
-- url     : https://prove2.me/submissions/4220922a-52e8-4f69-966f-5190a4ed5dbc

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_61.hex_95.Thm_Formalism_MainNotions_G_LatticeSystems_la_extO
import Theorems.hex_8b.hex_1f.Thm_Formalism_MainNotions_G_LatticeSystems_la_frob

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
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (s : ℕ) (g : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)) :
    extO G.O (G.P.ι v) (G.P.σ v) s (colSpan (G.P.W v) g) = colSpan G.O (la_tw (G.P.ι v) (G.P.σ v) s g) :=
  la_extO (G.P.ι v) (G.P.σ v) (G.P.j v) (la_frob G v) (G.P.setting v).ι_comp s g
end Formalism.MainNotions.G.LatticeSystems
