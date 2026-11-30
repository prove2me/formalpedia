-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.FiniteH.of_isZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:32:05.811375+00:00
-- url     : https://prove2.me/submissions/237672cb-2e32-4782-b3e9-e11ffcebc918

import Mathlib
import Definitions.hex_6d.hex_b2.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Support
import Definitions.hex_d7.hex_a6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CohFinite
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore
import Theorems.hex_fc.hex_52.Thm_GroundTheory_Arith_SchemeCoh_H_eq_zero_of_isZero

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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
open scoped ZeroObject
universe w' u
noncomputable section
variable {X : Scheme.{u}}
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
namespace GroundTheory.Arith.SchemeCoh
namespace FiniteH
theorem _root_.solution (A : Type*) [CommRing A] [Algebra A Γ(X, ⊤)] {F : X.Modules}
    (hF : IsZero F) : FiniteH.{w'} A F := fun p =>
  have : Subsingleton (Sheaf.H.{w'} (modulesAb F) p) :=
    ⟨fun x y => (H_eq_zero_of_isZero hF x).trans (H_eq_zero_of_isZero hF y).symm⟩
  Module.Finite.of_finite
end FiniteH
end GroundTheory.Arith.SchemeCoh
