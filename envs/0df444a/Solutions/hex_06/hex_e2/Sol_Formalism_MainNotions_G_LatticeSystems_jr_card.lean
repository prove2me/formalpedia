-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.jr_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:03:43.117586+00:00
-- url     : https://prove2.me/submissions/345f97c6-37a4-493f-9a5d-343af1b3db47

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_bb.hex_91.Thm_Formalism_MainNotions_G_LatticeSystems_jr_dim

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) : Nat.card (jr_J G) = ∏ v, dimV G.Kf (G.P.lam0 v) := by
  rw [Nat.card_pi, Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro v _
  rw [← jr_dim, Nat.card_pi]
end Formalism.MainNotions.G.LatticeSystems
