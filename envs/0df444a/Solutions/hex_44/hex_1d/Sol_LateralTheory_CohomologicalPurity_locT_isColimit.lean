-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.locT_isColimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:58:41.472713+00:00
-- url     : https://prove2.me/submissions/6f3082a6-73b6-4c22-b997-b10097a2e99b

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_3d.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_OffContBasicPfR
import Theorems.hex_9d.hex_b2.Thm_P2M_LateralTheory_CohomologicalPurity_awMap_mk__713bcb0a7923
import Theorems.hex_78.hex_d0.Thm_LateralTheory_CohomologicalPurity_locT_app
import Theorems.hex_eb.hex_7d.Thm_LateralTheory_CohomologicalPurity_locT_zero
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
variable {A B : Type} [CommRing A] [CommRing B] (f : A) {J : Type} [SmallCategory J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (φ : A →+* B) (t : D ⟶ (Functor.const J).obj (CommRingCat.of B))
  (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ)
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution [IsFiltered J] (hc : IsColimit (Cocone.mk _ t)) :
    Nonempty (IsColimit (Cocone.mk _ (locT f D s φ t he))) := by
  have hc' := isColimitOfPreserves (forget CommRingCat) hc
  haveI : ReflectsColimitsOfShape J (forget CommRingCat.{0}) := reflectsColimitsOfShape_of_reflectsIsomorphisms
  refine ⟨isColimitOfReflects (forget CommRingCat) (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)⟩
  · intro (z : Localization.Away (φ f))
    obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (φ f)) z
    obtain ⟨j, x', hx'⟩ := Types.jointly_surjective_of_isColimit hc' x
    change (t.app j).hom x' = x at hx'
    refine ⟨j, IsLocalization.mk' (Localization.Away ((s.app j).hom f)) x' (⟨_, pow_mem (Submonoid.mem_powers _) n⟩ : Submonoid.powers ((s.app j).hom f)), ?_⟩
    change _ = (locT f D s φ t he).app j _
    rw [locT_app, awMap_mk']
    subst hx'
    show IsLocalization.mk' (R := B) (M := Submonoid.powers (φ f)) (Localization.Away (φ f)) ((t.app j).hom x') _ = _
    congr 1
    apply Subtype.ext; simp [t_eq D s φ t he]
  · intro j a b hab
    have hab' : (locT f D s φ t he).app j (a - b) = 0 := by
      rw [map_sub, sub_eq_zero]; exact hab
    obtain ⟨k, g, hg⟩ := locT_zero f D s φ t he hc j _ hab'
    refine ⟨k, g, ?_⟩
    change (locD f D s).map g a = (locD f D s).map g b
    rw [map_sub, sub_eq_zero] at hg; exact hg
end LateralTheory.CohomologicalPurity
