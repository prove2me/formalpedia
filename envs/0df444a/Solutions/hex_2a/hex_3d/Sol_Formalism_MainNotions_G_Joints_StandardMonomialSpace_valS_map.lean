-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.valS_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:07:04.674588+00:00
-- url     : https://prove2.me/submissions/e1301466-9334-471c-94bd-0b39885c25d1

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_df.hex_44.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_sDegs_map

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
theorem _root_.solution [IsDomain R'] (f : R →+* R') (hf : Function.Injective f) {ι : Type} {n : ℕ} [NeZero n]
    (LL : Letters ι) (S : Set ι) (A : MvPolynomial (ι × Fin n) R) :
    valS LL S (MvPolynomial.map f A) = valS LL S A := by
  unfold valS; rw [sDegs_map f hf]
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
