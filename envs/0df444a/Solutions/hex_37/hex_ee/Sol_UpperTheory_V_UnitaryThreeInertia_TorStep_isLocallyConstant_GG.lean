-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.TorStep.isLocallyConstant_GG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:13:04.779485+00:00
-- url     : https://prove2.me/submissions/07927c85-5e7b-4904-a301-7f2a358cdf37

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TorStep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.TorStep
namespace UpperTheory.V.UnitaryThreeInertia.TorStep
theorem _root_.solution {A D : Type} [CommRing A] [Group D] [TopologicalSpace D] (η : D →* ℤˣ)
    (hη : IsLocallyConstant η) (r : D →* GG 3 A) (hr : HasMult η r) (h : IsLocallyConstant (mats r)) :
    IsLocallyConstant r := by
  refine IsLocallyConstant.desc _ (fun z : GG 3 A => (z.mat, z.right)) ?_ ?_
  · have : (fun z : GG 3 A => (z.mat, z.right)) ∘ r = fun g => (mats r g, η g) := by
      funext g
      exact Prod.ext rfl (hr g)
    rw [this]
    exact h.prodMk hη
  · intro z w e
    exact SemidirectProduct.ext (Units.ext (congrArg Prod.fst e)) (congrArg Prod.snd e)
end UpperTheory.V.UnitaryThreeInertia.TorStep
