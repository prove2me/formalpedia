-- Prove2me | solution 1 for LateralTheory.E.LeafSHSysPf.unit_of_cof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:31:48.358378+00:00
-- url     : https://prove2.me/submissions/2ddf1703-3988-4aab-8058-10f0d6eae88c

import Definitions.hex_5b.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBStalkPf
import Definitions.hex_31.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHSysPf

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafSHSysPf
open LateralTheory.E.E4 LateralTheory.E.LeafVanBStalkPf
namespace LateralTheory.E.LeafSHSysPf
theorem _root_.solution {J : Type} [SmallCategory J] [IsFiltered J] (D : J ⥤ CommRingCat.{0}) (c : Cocone D)
    (hc : IsColimit c) {Ω : Type} [Field Ω] (ω : c.pt →+* Ω)
    (H : ∀ (j : J) (E : Type) (_ : CommRing E) (_ : Algebra (D.obj j) E) (_ : Algebra.Etale (D.obj j) E) (ψ : E →+* Ω),
      ψ.comp (algebraMap (D.obj j) E) = ω.comp (c.ι.app j).hom →
      ∃ (j' : J) (g : j ⟶ j') (φ : E →+* D.obj j'), φ.comp (algebraMap (D.obj j) E) = (D.map g).hom ∧
        ω.comp ((c.ι.app j').hom.comp φ) = ψ)
    (a : c.pt) (ha : ω a ≠ 0) : IsUnit a := by
  obtain ⟨j, f, rfl⟩ := Limits.Concrete.isColimit_exists_rep D hc a
  have hu : IsUnit (ω ((c.ι.app j).hom f)) := isUnit_iff_ne_zero.2 ha
  have : Algebra.Etale (D.obj j) (Localization.Away f) := Algebra.Etale.of_isLocalizationAway f
  obtain ⟨j', g, φ, h1, -⟩ := H j (Localization.Away f) inferInstance inferInstance this
    (IsLocalization.Away.lift f (g := ω.comp (c.ι.app j).hom) hu) (IsLocalization.Away.lift_comp f hu)
  have e1 : (c.ι.app j).hom f = (c.ι.app j').hom ((D.map g).hom f) := by
    rw [← CommRingCat.comp_apply, c.w g]
  rw [e1, ← h1, RingHom.comp_apply]
  exact (IsLocalization.Away.algebraMap_isUnit f).map ((c.ι.app j').hom.comp φ)
end LateralTheory.E.LeafSHSysPf
