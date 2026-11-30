-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.restHfin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:11:51.403483+00:00
-- url     : https://prove2.me/submissions/c18cda59-87ca-456b-91bb-3c4e14320726

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_b2.hex_24.Thm_Formalism_MainNotions_G_LatticeSystems_fn_Htup_fg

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
theorem _root_.solution (G : GAtP p) : RestHfin G := by
  intro L hL
  obtain ⟨N, ⟨S, hS⟩, hle⟩ := fn_Htup_fg G L hL
  exact ⟨S, hS ▸ hle⟩
end Formalism.MainNotions.G.LatticeSystems
