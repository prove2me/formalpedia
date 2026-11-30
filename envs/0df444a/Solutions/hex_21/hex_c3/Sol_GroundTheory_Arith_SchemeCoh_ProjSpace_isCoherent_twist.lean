-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.isCoherent_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:20:38.023173+00:00
-- url     : https://prove2.me/submissions/a2f3efc1-db6e-4b43-ad78-e08cc1bc8c79

import Mathlib
import Definitions.hex_7f.hex_ce.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafCore
import Definitions.hex_d4.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_IsQuasicoherentTensorOfInvertible
import Definitions.hex_65.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafAlt
import Theorems.hex_54.hex_3c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_isInvertibleSheaf_twistingSheaf
import Theorems.hex_d2.hex_c5.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_tensor_of_invertible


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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
open ProjTwist
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution {G : (projectiveSpace A n).Modules} (hG : IsCoherent G) (k : ℤ) :
    IsCoherent (twist G k) :=
  isCoherent_tensor_of_invertible hG (isInvertibleSheaf_twistingSheaf k)
end GroundTheory.Arith.SchemeCoh.ProjSpace
