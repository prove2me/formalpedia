-- Prove2me | solution 1 for GlobalTheory.EtC.Tr.finite_fibrePointsLE_of_isAffine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:38.543114+00:00
-- url     : https://prove2.me/submissions/3c086158-fcf8-4f0c-afb5-75f9bacd6003

import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_65.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFibreFieldPointsCardLEOfIsFiniteIsAffine
import Theorems.hex_1c.hex_22.Thm_GlobalTheory_EtC_Tr_ringHom_count_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr
namespace GlobalTheory.EtC.Tr
theorem _root_.solution : ∀ {Z X : Scheme.{0}} (f : Z ⟶ X) [IsFinite f] [IsAffine X],
    ∃ n, GlobalTheory.EtC.Tr.FibrePointsLE f n := by
  intro Z X f _ _
  haveI := isAffine_of_isAffineHom f
  obtain ⟨n, hn⟩ := ringHom_count_bound f.appTop.hom f.finite_appTop
  refine ⟨n, fun K _ y s hs hinj => ?_⟩
  refine hn K (y.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom
    (fun j => ((s j).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom) (fun j => ?_) ?_
  · rw [← hs j, Scheme.Hom.comp_appTop, Category.assoc]
    simp only [CommRingCat.hom_comp]
  · intro i j h
    apply hinj
    apply ext_of_isAffine
    exact (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of K)).hom).1 (CommRingCat.hom_ext h)
end GlobalTheory.EtC.Tr
