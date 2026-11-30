-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.ht_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:07:49.849179+00:00
-- url     : https://prove2.me/submissions/8c9564e3-a764-4262-b971-0c7d93a35517

import Definitions.hex_b4.hex_7f.Def_Development_EtaleCohomology_CohomologicalPurity_OffChaseGeoOf
import Definitions.hex_46.hex_94.Def_Development_EtaleCohomology_CohomologicalPurity_ResLECompIsoOpenInfPreimageHomNaturality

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
theorem _root_.solution (q : ℕ) {J : Type} [SmallCategory J] (X Y : J → Spc) (X0 Y0 : Spc) (a : ∀ j, X0 ⟶ X j)
    (b : ∀ j, Y0 ⟶ Y j) (ma : ∀ {j k : J} (_ : j ⟶ k), X k ⟶ X j) (mb : ∀ {j k : J} (_ : j ⟶ k), Y k ⟶ Y j)
    (α : ∀ j, X j ≅ Y j) (α0 : X0 ≅ Y0) (hab : ∀ j, a j ≫ (α j).hom = α0.hom ≫ b j)
    (hm : ∀ j k (f : j ⟶ k), ma f ≫ (α j).hom = (α k).hom ≫ mb f) (n i : ℤ)
    (H : (∀ x : Ht q X0 n i, ∃ j, ∃ y, pull _ (a j) (tw q i) n y = x) ∧
      ∀ j y, pull _ (a j) (tw q i) n y = 0 → ∃ (k : J) (f : j ⟶ k), pull _ (ma f) (tw q i) n y = 0) :
    (∀ x : Ht q Y0 n i, ∃ j, ∃ y, pull _ (b j) (tw q i) n y = x) ∧
      ∀ j y, pull _ (b j) (tw q i) n y = 0 → ∃ (k : J) (f : j ⟶ k), pull _ (mb f) (tw q i) n y = 0 := by
  have hba : ∀ j, b j ≫ (α j).inv = α0.inv ≫ a j := fun j => by
    rw [Iso.comp_inv_eq, Category.assoc, hab, Iso.inv_hom_id_assoc]
  refine ⟨fun x => ?_, fun j y hy => ?_⟩
  · obtain ⟨j, y, hy⟩ := H.1 (pull _ α0.hom (tw q i) n x)
    refine ⟨j, pull _ (α j).inv (tw q i) n y, ?_⟩
    rw [← pull_comp, hba, pull_comp, hy, ← pull_comp, Iso.inv_hom_id, pull_id]
  · have h0 : pull _ (a j) (tw q i) n (pull _ (α j).hom (tw q i) n y) = 0 := by
      rw [← pull_comp, hab, pull_comp, hy, map_zero]
    obtain ⟨k, f, hk⟩ := H.2 j _ h0
    refine ⟨k, f, ?_⟩
    have : pull _ (mb f) (tw q i) n y = pull _ (α k).inv (tw q i) n (pull _ (ma f) (tw q i) n (pull _ (α j).hom (tw q i) n y)) := by
      rw [← pull_comp, ← pull_comp, Category.assoc, hm, Iso.inv_hom_id_assoc]
    rw [this, hk, map_zero]
end LateralTheory.CohomologicalPurity
