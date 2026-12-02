-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_zmodRepOfTorsion___apply_1e5056481ed1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:24:51.365873+00:00
-- url     : https://prove2.me/submissions/a6f086ed-f716-4d36-a6b8-321c8400a91f

import Mathlib
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Definitions.hex_84.hex_22.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Scalars

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory groupCohomology
universe u
variable {G : Type} [Group G] (l : ℕ) (A : Rep.{0} (ULift.{0} ℤ) G)
  (hA : ∀ a : A, l • a = 0)
namespace GroundTheory.ProfCoh
theorem _root_.solution (g : G) (a : A) :
    (zmodRepOfTorsion l A hA).ρ g a = A.ρ g a :=
  rfl
end GroundTheory.ProfCoh
