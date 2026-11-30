-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.oj_sup_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:07:44.316415+00:00
-- url     : https://prove2.me/submissions/5577fd4c-310c-4382-852e-5518e1628910

import Definitions.hex_b4.hex_7f.Def_Development_EtaleCohomology_CohomologicalPurity_OffChaseGeoOf
import Definitions.hex_46.hex_94.Def_Development_EtaleCohomology_CohomologicalPurity_ResLECompIsoOpenInfPreimageHomNaturality
import Theorems.hex_e3.hex_14.Thm_LateralTheory_CohomologicalPurity_off_sup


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
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution {A : Type} [CommRing A] {J : Type} [SmallCategory J] (D : J ⥤ CommRingCat.{0})
    (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D) (I1 I2 : Ideal A) (j : J) :
    oj D s I1 j ⊔ oj D s I2 j = oj D s (I1 ⊔ I2) j := by
  unfold oj; rw [Ideal.map_sup, off_sup]
end LateralTheory.CohomologicalPurity
