-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.reesInr_eq_resO_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:38:36.370071+00:00
-- url     : https://prove2.me/submissions/f33f39e5-47ec-4728-85be-716cb879a876

import Mathlib
import Definitions.hex_a3.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheaf
import Definitions.hex_48.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesNatural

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
variable {A : Type u} [CommRing A] (I : Ideal A) (X : Scheme.{u}) [X.Over (Spec (.of A))]
variable {I X}
attribute [local instance] algebraOfOver
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (V : X.Opens) (r : reesAlgebra I) :
    reesInr I V r = resO (le_top : reesPr I X ⁻¹ᵁ V ≤ ⊤)
      (algebraMap (reesAlgebra I) Γ(reesScheme I X, ⊤) r) :=
  rfl
end GroundTheory.Arith.SchemeCoh
