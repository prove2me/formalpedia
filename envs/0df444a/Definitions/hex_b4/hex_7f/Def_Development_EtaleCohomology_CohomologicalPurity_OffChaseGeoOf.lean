-- Prove2me | Definitions.hex_b4.hex_7f.Def_Development_EtaleCohomology_CohomologicalPurity_OffChaseGeoOf
-- name    : Development_EtaleCohomology_CohomologicalPurity_OffChaseGeoOf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:00:03.216444+00:00
-- url     : https://prove2.me/theorems/b47f8ff6-2d68-5f74-b707-d56669239e68
-- title:
--   Off Chase Geo Of
-- statement:
--   Definitions and structural lemmas for Off Chase Geo Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffChaseGeoOf.lean

import Definitions.hex_fa.hex_7d.Def_Development_EtaleCohomology_CohomologicalPurity_EtalePurityContinuityOffClosedOfLocalAndChase
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_47.hex_cd.Thm_LateralTheory_CohomologicalPurity_dbl_map_comp
import Theorems.hex_3e.hex_7a.Thm_LateralTheory_CohomologicalPurity_off_map_comp
import Theorems.hex_8b.hex_81.Thm_LateralTheory_CohomologicalPurity_opnMap_comp
import Theorems.hex_76.hex_62.Thm_LateralTheory_CohomologicalPurity_opnMap_congr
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
theorem resLE_id' {X : Scheme.{0}} (U : X.Opens) (h : U ≤ (𝟙 X) ⁻¹ᵁ U) : Scheme.Hom.resLE (𝟙 X) U U h = 𝟙 _ := by
  rw [← cancel_mono U.ι, Scheme.Hom.resLE_comp_ι, Category.comp_id, Category.id_comp]
theorem opnMap_id {X : Scheme.{0}} (U : X.Opens) (h : U ≤ (𝟙 X) ⁻¹ᵁ U) : opnMap (𝟙 X) U U h = 𝟙 _ := by
  apply Arrow.hom_ext
  · change sch.map _ = 𝟙 _
    rw [resLE_id']; exact sch.map_id _
  · exact sch.map_id X
theorem mapA_le {X' X : Scheme.{0}} (f : X' ⟶ X) (U V : X.Opens) (U' V' : X'.Opens) (hU : U' ≤ f ⁻¹ᵁ U)
    (hV : V' ≤ f ⁻¹ᵁ V) : V'.ι ⁻¹ᵁ U' ≤ (f.resLE V V' hV) ⁻¹ᵁ (V.ι ⁻¹ᵁ U) := by
  intro x hx
  change V.ι ((f.resLE V V' hV) x) ∈ U
  rw [← Scheme.Hom.comp_apply, Scheme.Hom.resLE_comp_ι, Scheme.Hom.comp_apply]
  exact hU hx
def mapA {X' X : Scheme.{0}} (f : X' ⟶ X) (U V : X.Opens) (U' V' : X'.Opens) (hU : U' ≤ f ⁻¹ᵁ U)
    (hV : V' ≤ f ⁻¹ᵁ V) : opn (V'.ι ⁻¹ᵁ U') ⟶ opn (V.ι ⁻¹ᵁ U) :=
  opnMap (f.resLE V V' hV) _ _ (mapA_le f U V U' V' hU hV)
theorem mapA_congr {X' X : Scheme.{0}} {f g : X' ⟶ X} (e : f = g) (U V : X.Opens) (U' V' : X'.Opens)
    (hU : U' ≤ f ⁻¹ᵁ U) (hV : V' ≤ f ⁻¹ᵁ V) (hU' : U' ≤ g ⁻¹ᵁ U) (hV' : V' ≤ g ⁻¹ᵁ V) :
    mapA f U V U' V' hU hV = mapA g U V U' V' hU' hV' := by
  subst e; rfl
theorem mapA_id {X : Scheme.{0}} (U V : X.Opens) (hU : U ≤ (𝟙 X) ⁻¹ᵁ U) (hV : V ≤ (𝟙 X) ⁻¹ᵁ V) :
    mapA (𝟙 X) U V U V hU hV = 𝟙 _ := by
  unfold mapA
  rw [opnMap_congr (resLE_id' V hV), ← opnMap_id]
  · rfl
theorem mapA_comp {X'' X' X : Scheme.{0}} (g : X'' ⟶ X') (f : X' ⟶ X) (U V : X.Opens) (U' V' : X'.Opens)
    (U'' V'' : X''.Opens) (hU : U' ≤ f ⁻¹ᵁ U) (hV : V' ≤ f ⁻¹ᵁ V) (hU' : U'' ≤ g ⁻¹ᵁ U') (hV' : V'' ≤ g ⁻¹ᵁ V')
    (hU2 : U'' ≤ (g ≫ f) ⁻¹ᵁ U) (hV2 : V'' ≤ (g ≫ f) ⁻¹ᵁ V) :
    mapA g U' V' U'' V'' hU' hV' ≫ mapA f U V U' V' hU hV = mapA (g ≫ f) U V U'' V'' hU2 hV2 := by
  have e : g.resLE V' V'' hV' ≫ f.resLE V V' hV = (g ≫ f).resLE V V'' hV2 := by
    rw [Scheme.Hom.resLE_comp_resLE]
  have h : V''.ι ⁻¹ᵁ U'' ≤ (g.resLE V' V'' hV' ≫ f.resLE V V' hV) ⁻¹ᵁ (V.ι ⁻¹ᵁ U) := by
    rw [e]; exact mapA_le (g ≫ f) U V U'' V'' hU2 hV2
  unfold mapA
  rw [← opnMap_comp _ _ _ _ _ _ _ h]
  exact opnMap_congr e _ _ _ _
section Sys
variable {A : Type} [CommRing A] {J : Type} [SmallCategory J] (D : J ⥤ CommRingCat.{0})
  (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
def oj (I : Ideal A) (j : J) : (Spec (D.obj j)).Opens := off (D.obj j) (I.map (s.app j).hom)
theorem s_nat {j k : J} (f : j ⟶ k) : s.app k = s.app j ≫ D.map f := by
  have := s.naturality f
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at this
  exact this
theorem oj_pre (I : Ideal A) {j k : J} (f : j ⟶ k) : oj D s I k = Spec.map (D.map f) ⁻¹ᵁ oj D s I j := by
  unfold oj
  rw [s_nat D s f, CommRingCat.hom_comp]
  exact off_map_comp I (s.app j).hom (D.map f).hom
theorem ojsup_pre (I1 I2 : Ideal A) {j k : J} (f : j ⟶ k) :
    oj D s I1 k ⊔ oj D s I2 k ≤ Spec.map (D.map f) ⁻¹ᵁ (oj D s I1 j ⊔ oj D s I2 j) := by
  intro x hx
  rw [oj_pre D s I1 f, oj_pre D s I2 f] at hx
  exact hx
def sysU (U V : ∀ j, (Spec (D.obj j)).Opens) (hU : ∀ j k (f : j ⟶ k), U k ≤ Spec.map (D.map f) ⁻¹ᵁ U j)
    (hV : ∀ j k (f : j ⟶ k), V k ≤ Spec.map (D.map f) ⁻¹ᵁ V j) : Jᵒᵖ ⥤ Arrow Spc where
  obj j := opn ((V j.unop).ι ⁻¹ᵁ U j.unop)
  map f := mapA (Spec.map (D.map f.unop)) _ _ _ _ (hU _ _ f.unop) (hV _ _ f.unop)
  map_id j := by
    have e : Spec.map (D.map (𝟙 j).unop) = 𝟙 _ := by rw [unop_id, D.map_id, Spec.map_id]
    exact (mapA_congr e _ _ _ _ _ _ (fun x hx => hx) (fun x hx => hx)).trans (mapA_id _ _ _ _)
  map_comp {a b c} f g := by
    have e : Spec.map (D.map (f ≫ g).unop) = Spec.map (D.map f.unop) ≫ Spec.map (D.map g.unop) := by
      rw [unop_comp, D.map_comp, Spec.map_comp]
    exact (mapA_congr e _ _ _ _ _ _ (fun x hx => hU _ _ g.unop (hU _ _ f.unop hx))
      (fun x hx => hV _ _ g.unop (hV _ _ f.unop hx))).trans (mapA_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
end Sys
theorem exc_nat {X' X : Scheme.{0}} (f : X' ⟶ X) (U V : X.Opens) (U' V' : X'.Opens) (hU : U' ≤ f ⁻¹ᵁ U)
    (hV : V' ≤ f ⁻¹ᵁ V) (hW : U' ⊔ V' ≤ f ⁻¹ᵁ (U ⊔ V)) :
    mapA f U V U' V' hU hV ≫ excMap U V = excMap U' V' ≫ mapA f U (U ⊔ V) U' (U' ⊔ V') hU hW := by
  apply Arrow.hom_ext
  · change sch.map _ ≫ sch.map _ = sch.map _ ≫ sch.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    rw [← cancel_mono (Scheme.Opens.ι _), ← cancel_mono (Scheme.Opens.ι _)]
    simp only [Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.homOfLE_ι, Scheme.Hom.resLE_comp_ι_assoc,
      Scheme.homOfLE_ι_assoc]
  · change sch.map _ ≫ sch.map _ = sch.map _ ≫ sch.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    rw [← cancel_mono (Scheme.Opens.ι _)]
    simp only [Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι_assoc]
section Glue
variable {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (I1 I2 : Ideal A) {J : Type} [SmallCategory J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (t : D ⟶ (Functor.const J).obj (CommRingCat.of B))
theorem oinf_pre (I : Ideal A) (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ) (j : J) :
    off B (I.map φ) = Spec.map (t.app j) ⁻¹ᵁ oj D s I j := by
  have h : φ = (t.app j).hom.comp (s.app j).hom := by rw [← CommRingCat.hom_comp, he]; rfl
  unfold oj
  rw [h]
  exact off_map_comp I (s.app j).hom (t.app j).hom
def sysA : Jᵒᵖ ⥤ Arrow Spc :=
  sysU D (oj D s I1) (oj D s I2) (fun _ _ f => (oj_pre D s I1 f).le) (fun _ _ f => (oj_pre D s I2 f).le)
def sysB : Jᵒᵖ ⥤ Arrow Spc :=
  sysU D (oj D s I1) (fun j => oj D s I1 j ⊔ oj D s I2 j) (fun _ _ f => (oj_pre D s I1 f).le)
    (fun _ _ f => ojsup_pre D s I1 I2 f)
def limA : Arrow Spc := opn ((off B (I2.map φ)).ι ⁻¹ᵁ off B (I1.map φ))
def limB : Arrow Spc := opn ((off B (I1.map φ) ⊔ off B (I2.map φ)).ι ⁻¹ᵁ off B (I1.map φ))
def conA (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ) (j : J) : limA φ I1 I2 ⟶ (sysA I1 I2 D s).obj (op j) :=
  mapA (Spec.map (t.app j)) _ _ _ _ (oinf_pre φ D s t I1 he j).le (oinf_pre φ D s t I2 he j).le
theorem oinfsup_pre (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ) (j : J) :
    off B (I1.map φ) ⊔ off B (I2.map φ) ≤ Spec.map (t.app j) ⁻¹ᵁ (oj D s I1 j ⊔ oj D s I2 j) := by
  intro x hx
  rw [oinf_pre φ D s t I1 he j, oinf_pre φ D s t I2 he j] at hx
  exact hx
def conB (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ) (j : J) : limB φ I1 I2 ⟶ (sysB I1 I2 D s).obj (op j) :=
  mapA (Spec.map (t.app j)) _ _ _ _ (oinf_pre φ D s t I1 he j).le (oinfsup_pre φ I1 I2 D s t he j)
def excAB : sysA I1 I2 D s ⟶ sysB I1 I2 D s where
  app j := excMap (oj D s I1 j.unop) (oj D s I2 j.unop)
  naturality a b f := exc_nat _ _ _ _ _ (oj_pre D s I1 f.unop).le (oj_pre D s I2 f.unop).le _
end Glue
section Leaves
def OCG_AL : Prop := ∀ (q : ℕ) {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (I1 I2 : Ideal A) (J : Type)
  [SmallCategory J] [IsFiltered J] (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (t : D ⟶ (Functor.const J).obj (CommRingCat.of B)), IsColimit (Cocone.mk _ t) →
  ∀ (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ) (m i : ℤ), HtOffCont q φ (I1 * I2) D s t m i →
  ContL q (sysA I1 I2 D s) (limA φ I1 I2) (conA φ I1 I2 D s t he) m i
def OCG_BL : Prop := ∀ (q : ℕ) {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (I1 I2 : Ideal A) (J : Type)
  [SmallCategory J] [IsFiltered J] (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (t : D ⟶ (Functor.const J).obj (CommRingCat.of B)), IsColimit (Cocone.mk _ t) →
  ∀ (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ) (m i : ℤ), HtOffCont q φ I1 D s t m i →
  ContL q (sysB I1 I2 D s) (limB φ I1 I2) (conB φ I1 I2 D s t he) m i
def OCG_BR : Prop := ∀ (q : ℕ) {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (I1 I2 : Ideal A) (J : Type)
  [SmallCategory J] [IsFiltered J] (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (t : D ⟶ (Functor.const J).obj (CommRingCat.of B)), IsColimit (Cocone.mk _ t) →
  ∀ (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ) (n i : ℤ),
  ContR q (sysB I1 I2 D s) (limB φ I1 I2) (conB φ I1 I2 D s t he) n i → HtOffCont q φ (I1 ⊔ I2) D s t n i
end Leaves
end LateralTheory.CohomologicalPurity


