-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.contR_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:04:41.124509+00:00
-- url     : https://prove2.me/submissions/3b642023-f535-4c84-9038-aff540675c35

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
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution (q : ℕ) {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (I1 I2 : Ideal A) {J : Type}
    [SmallCategory J] (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
    (t : D ⟶ (Functor.const J).obj (CommRingCat.of B)) (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ)
    (m i : ℤ) (H : HtOffCont q φ I2 D s t m i) :
    ContR q (sysA I1 I2 D s) (limA φ I1 I2) (conA φ I1 I2 D s t he) m i := by
  refine ⟨fun x => ?_, fun j y hy => ?_⟩
  · obtain ⟨j, _h, y, hy⟩ := H.1 x
    exact ⟨j, y, hy⟩
  · obtain ⟨k, f, _h, hk⟩ := H.2 j (oinf_pre φ D s t I2 he j).le y hy
    exact ⟨k, f, hk⟩
end LateralTheory.CohomologicalPurity
