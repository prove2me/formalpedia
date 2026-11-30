-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.glMap_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:51:42.576146+00:00
-- url     : https://prove2.me/submissions/30ec9055-6f61-45dc-a3fd-da17446e4d52

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_51.hex_3f.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_genMat_det_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
variable {R R' : Type} [CommRing R] [CommRing R']
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution [IsDomain R'] (f : R →+* R') (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (glMap f n) := by
  unfold glMap
  refine IsLocalization.map_injective_of_injective' (hN := ?_) (hf' := MvPolynomial.map_injective f hf) ..
  rintro ⟨k, hk⟩
  exact pow_ne_zero k (genMat_det_ne_zero R' n) hk
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
