-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.fromOfGlobalSections_toSpecBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:52:36.390482+00:00
-- url     : https://prove2.me/submissions/4d285b79-a922-414d-a56b-4adbb6596a47

import Mathlib
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
import Definitions.hex_b9.hex_e0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SegreGlue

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
open AlgebraicGeometry CategoryTheory Limits Opposite HomogeneousLocalization MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable (A : Type u) [CommRing A] (n m : ℕ)
variable {n m}
variable {A}
variable (A)
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution {N : ℕ} {O : Scheme.{u}}
    (φ : MvPolynomial (Fin (N + 1)) A →+* Γ(O, ⊤))
    (hφ : (HomogeneousIdeal.irrelevant (grading A N)).toIdeal.map φ = ⊤) :
    Proj.fromOfGlobalSections (grading A N) φ hφ ≫ toSpecBase A N =
      O.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ.comp C)) := by
  rw [toSpecBase, Proj.fromOfGlobalSections_toSpecZero_assoc, ← Spec.map_comp]
  rfl
end GroundTheory.Arith.SchemeCoh.ProjSpace
