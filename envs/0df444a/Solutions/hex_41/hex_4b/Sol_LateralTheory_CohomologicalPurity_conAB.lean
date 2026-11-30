-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.conAB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:04:51.636268+00:00
-- url     : https://prove2.me/submissions/839c9eb7-8ab1-4749-a7c5-aeb21ca91584

import Definitions.hex_fa.hex_7d.Def_Development_EtaleCohomology_CohomologicalPurity_EtalePurityContinuityOffClosedOfLocalAndChase
import Definitions.hex_b4.hex_7f.Def_Development_EtaleCohomology_CohomologicalPurity_OffChaseGeoOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
variable {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (I1 I2 : Ideal A) {J : Type} [SmallCategory J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (t : D ⟶ (Functor.const J).obj (CommRingCat.of B))
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ) (j : J) :
    conA φ I1 I2 D s t he j ≫ (excAB I1 I2 D s).app (op j) =
      excMap (off B (I1.map φ)) (off B (I2.map φ)) ≫ conB φ I1 I2 D s t he j :=
  exc_nat _ _ _ _ _ _ _ _
end LateralTheory.CohomologicalPurity
