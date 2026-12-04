-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.reesSectionsMap_reesInc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:30:05.253262+00:00
-- url     : https://prove2.me/submissions/f3a88469-b06c-4b7e-87ad-c89ebf8841ca

import Mathlib
import Definitions.hex_48.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesNatural
import Definitions.hex_4b.hex_70.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdealMul
import Definitions.hex_39.hex_e4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CechFamily
import Definitions.hex_d3.hex_6e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalDegree
import Theorems.hex_f8.hex_58.Thm_GroundTheory_Arith_SchemeCoh_reesSectionsEquiv_apply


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
universe u
noncomputable section
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] {F : X.Modules}
variable [F.IsQuasicoherent]
variable (hF : IsCoherent F)
variable {V : X.Opens} (hV : IsAffineOpen V)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (n : ℕ) (g : Γ(idealPow I F n, V)) :
    reesSectionsMap I hF hV (reesInc I hF hV n g) =
      PolynomialModule.lsingle A n ((idealPowι I F n).app V g) := by
  rw [← reesSectionsEquiv_apply]
  change ((reesSectionsEquiv I hF hV ((reesSectionsEquiv I hF hV).symm _)) :
    PolynomialModule A Γ(F, V)) = _
  rw [AddEquiv.apply_symm_apply]
  rfl
end GroundTheory.Arith.SchemeCoh
