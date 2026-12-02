-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.polyRingInv_polyRingHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:20:15.592155+00:00
-- url     : https://prove2.me/submissions/4d51358e-c348-46f7-994e-801a1ee6770e

import Mathlib
import Definitions.hex_0a.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheafBase
import Definitions.hex_92.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackBaseChange
import Definitions.hex_ea.hex_98.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSections

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
noncomputable section
variable {A : Type u} [CommRing A] {I : Ideal A} {X : Scheme.{u}} [X.Over (Spec (.of A))]
  {F : X.Modules} {V : X.Opens}
variable (hF : IsCoherent F) (hV : IsAffineOpen V)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (s : polyRing I V) :
    polyRingInv (I := I) (V := V) (polyRingHom hV s) = s :=
  (polyRingEquiv hV).symm_apply_apply s
end GroundTheory.Arith.SchemeCoh
