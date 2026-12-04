-- Prove2me | solution 1 for GroundTheory.ProfCoh.OrderTwo.inv_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:33:06.697102+00:00
-- url     : https://prove2.me/submissions/cee02747-aeee-4c0a-a096-fe556cf5fd93

import Mathlib
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_5f.hex_6d.Def_GroundTheory_ProfiniteCohomology_RealPlaces_OrderTwo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory groupCohomology
open GroundTheory.ProfCoh.OrderTwo
variable {G : Type} [Group G] {c : G}
namespace GroundTheory.ProfCoh.OrderTwo
theorem _root_.solution (hG : ∀ g : G, g = 1 ∨ g = c) (hc : c ≠ 1) : c⁻¹ = c :=
  inv_eq_of_mul_eq_one_right (mul_self_eq_one hG hc)
end GroundTheory.ProfCoh.OrderTwo
