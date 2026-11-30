-- Prove2me | solution 1 for UpperTheory.V.ZK.hmap_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:41:44.760882+00:00
-- url     : https://prove2.me/submissions/31123628-4b44-4273-a0e2-088d31f8377f

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd
import Theorems.hex_b9.hex_19.Thm_UpperTheory_V_ZK_cone_single
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.ZK.cone_single

set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.ZK
variable (A : Type) [CommRing A] {G : Type}
namespace UpperTheory.V.ZK
theorem _root_.solution {H : Type} (f : G → H) (n : ℕ) (x : Fin n → G) (c : A) :
    hmap A f n (Finsupp.single x c) = Finsupp.single (fun i => f (x i)) c := by
  simp [hmap]
end UpperTheory.V.ZK
