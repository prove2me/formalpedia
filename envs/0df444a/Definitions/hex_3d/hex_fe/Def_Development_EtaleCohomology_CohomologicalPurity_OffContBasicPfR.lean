-- Prove2me | Definitions.hex_3d.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_OffContBasicPfR
-- name    : Development_EtaleCohomology_CohomologicalPurity_OffContBasicPfR
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:37:45.235278+00:00
-- url     : https://prove2.me/theorems/3dfe62e3-16fa-528d-96f6-885d3a5379a9
-- title:
--   Off Cont Basic Pf R
-- statement:
--   Definitions and structural lemmas for Off Cont Basic Pf R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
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
namespace LateralTheory.CohomologicalPurity
set_option backward.isDefEq.respectTransparency.types false in

def opIso {R : CommRingCat.{0}} (g : R) (U : (Spec R).Opens)
    (hU : U = PrimeSpectrum.basicOpen g) : U.toScheme ≅ Spec (CommRingCat.of (Localization.Away g)) :=
  IsOpenImmersion.isoOfRangeEq (Scheme.Opens.ι U) (Spec.map (CommRingCat.ofHom (algebraMap R _)))
    (by
      subst hU
      simp only [Scheme.Opens.range_ι]
      exact (PrimeSpectrum.localization_away_comap_range (Localization.Away g) g).symm)
def awMap {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S) (g : R) (g' : S) (hg : ψ g = g') :
    Localization.Away g →+* Localization.Away g' :=
  IsLocalization.map (M := Submonoid.powers g) (T := Submonoid.powers g') _ ψ
    (by rw [Submonoid.powers_le]; exact ⟨1, by simp [hg]⟩)
theorem awMap_eq {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S) (g : R) (g' : S) (hg : ψ g = g') (x : R) :
    awMap ψ g g' hg (algebraMap R _ x) = algebraMap S _ (ψ x) := by
  simp [awMap]
theorem awMap_ext {R S : Type} [CommRing R] [CommRing S] (g : R) {u v : Localization.Away g →+* S}
    (h : ∀ x, u (algebraMap R _ x) = v (algebraMap R _ x)) : u = v :=
  IsLocalization.ringHom_ext (Submonoid.powers g) (RingHom.ext h)
section
variable {A B : Type} [CommRing A] [CommRing B] (f : A) {J : Type} [SmallCategory J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
theorem ocb_s_nat {j k : J} (g : j ⟶ k) : (D.map g).hom ((s.app j).hom f) = (s.app k).hom f := by
  have := s.naturality g
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at this
  rw [this]; rfl
def locD : J ⥤ CommRingCat.{0} where
  obj j := CommRingCat.of (Localization.Away ((s.app j).hom f))
  map {j k} g := CommRingCat.ofHom (awMap (D.map g).hom ((s.app j).hom f) ((s.app k).hom f) (ocb_s_nat f D s g))
  map_id j := by
    ext1; apply awMap_ext; intro x
    simp [awMap_eq]
  map_comp {j k l} g h := by
    ext1; apply awMap_ext; intro x
    simp [awMap_eq]
variable (φ : A →+* B) (t : D ⟶ (Functor.const J).obj (CommRingCat.of B))
  (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ)
include he in
theorem t_eq (j : J) (a : A) : (t.app j).hom ((s.app j).hom a) = φ a := by
  rw [← CommRingCat.comp_apply, he j]; rfl
def locT : locD f D s ⟶ (Functor.const J).obj (CommRingCat.of (Localization.Away (φ f))) where
  app j := CommRingCat.ofHom (awMap (t.app j).hom ((s.app j).hom f) (φ f) (t_eq D s φ t he j f))
  naturality {j k} g := by
    ext1; apply awMap_ext; intro x
    simp only [locD, Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id, CommRingCat.hom_comp,
      CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply, awMap_eq]
    rw [← CommRingCat.comp_apply, t.naturality g]; simp
end
section
variable {A B : Type} [CommRing A] [CommRing B] (f : A) {J : Type} [SmallCategory J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (φ : A →+* B) (t : D ⟶ (Functor.const J).obj (CommRingCat.of B))
  (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ)
end
end LateralTheory.CohomologicalPurity


