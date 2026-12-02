-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.theta_kernel_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:27:18.441158+00:00
-- url     : https://prove2.me/submissions/a31a4b15-5400-4a4c-841b-60d977f452b2

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_41.hex_e9.Thm_Formalism_MainNotions_G_LatticeSystems_instance_of_lemma_J
import Theorems.hex_d8.hex_03.Thm_Formalism_MainNotions_G_LatticeSystems_restJAll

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (G : GAtP p) (hA : admitted D G) : Conclusion1 D G :=
  instance_of_lemma_J D G hA (restJAll G)
end Formalism.MainNotions.G.LatticeSystems
