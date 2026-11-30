-- Prove2me | solution 1 for GlobalTheory.exists_torsion_sections_of_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:04:25.206208+00:00
-- url     : https://prove2.me/submissions/c80c0596-becb-41ae-b49e-d92e34b4a48a

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_29.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenOfIsLocallyNoetherian
import Definitions.hex_f4.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelCoverField
import Definitions.hex_e6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionSectionsOfRoot
import Theorems.hex_b6.hex_fd.Thm_GlobalTheory_TorsionSections_exists_index
import Theorems.hex_42.hex_7e.Thm_GlobalTheory_TorsionSections_exists_secCond_iff
import Theorems.hex_06.hex_95.Thm_GlobalTheory_TorsionSections_exists_section_secCond
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_a1.hex_bb.Thm_GlobalTheory_LevCover_M_pos
import Theorems.hex_d5.hex_af.Thm_GlobalTheory_LevCover_datum_free
import Theorems.hex_d3.hex_54.Thm_GlobalTheory_LevCover_exists_finite_mod
import Theorems.hex_61.hex_6c.Thm_GlobalTheory_LevCover_exists_idem
import Theorems.hex_fa.hex_44.Thm_P2M_GlobalTheory_ObjPull_toUnit_left__451ae05f1437
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory
open LevCover TorsionSections
namespace GlobalTheory
theorem _root_.solution : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (B F : Type) [CommRing B] [Field F] (b : Base l B) (S : Scheme.{0}) (s : S ⟶ Sp B) (sF : S ⟶ Sp F) (o : Obj D l b s) (z : F), IsReduced S → IsLocallyNoetherian S → IsPrimitiveRoot z l.M → ∃ (I : Type) (_ : Finite I) (σ : I → (𝟙_ (Over S) ⟶ o.t.G)), (∀ i, σ i ^ l.M = 1) ∧ (∀ (k : Type) [Field k] [IsAlgClosed k] (u : Sp k ⟶ S) (y : Over.mk u ⟶ o.t.G), y ^ l.M = 1 → ∃ i, y.left = u ≫ (σ i).left) ∧ ∀ (r : S ⟶ S) (ν : SABMap o.t o.t r), r ≫ sF = sF → (∀ x, (o.eta x).left ≫ ν.φ = r ≫ (o.eta x).left) → ∀ i, (σ i).left ≫ ν.φ = r ≫ (σ i).left := by
  intro hL _ _ E _ _ _ H D l B F _ _ b S s sF o z _ _ hz
  obtain ⟨u, rfl⟩ := hz.isUnit (M_pos l).ne'
  have hu : IsPrimitiveRoot u l.M := IsPrimitiveRoot.coe_units_iff.1 hz
  obtain ⟨e, he, he'⟩ := exists_idem l
  obtain ⟨_, _⟩ := datum_free D
  obtain ⟨κ, _, q, hq⟩ := exists_finite_mod D.La (M_pos l)
  let rep : Set.range q → D.La := fun c => c.2.choose
  have hrep : ∀ a, ∃ j d, a = rep j + l.M • d := fun a =>
    ⟨⟨q a, a, rfl⟩, hq _ _ (⟨a, rfl⟩ : q a ∈ Set.range q).choose_spec⟩
  choose σ hσ using exists_section_secCond hL o sF hu he he' hrep
  have h0 : ∀ a a', SecCond o sF u e (H.bar (1 - e)) rep a a' _ (σ a a') := fun a a' =>
    (hσ a a' _ _).2 (by rw [toUnit_unique (toUnit _) (𝟙 _), Category.id_comp])
  refine ⟨Set.range q × Set.range q, inferInstance, fun i => σ (rep i.1) (rep i.2), fun i => (h0 _ _).1,
    fun k _ _ x y hy => ?_, fun r ν hr hν i => ?_⟩
  · obtain ⟨I, w, hw, HI⟩ := exists_secCond_iff o sF hu x
    obtain ⟨i, j, h⟩ := exists_index I (M_pos l) hw (e := e) (f := H.bar (1 - e)) hrep hy
    refine ⟨(i, j), ?_⟩
    rw [(hσ _ _ _ _).1 ((HI e he _ (Ideal.mem_map_of_mem _ he') _ rep _ _ y).2 h), Over.comp_left,
      ObjPull.toUnit_left']
    rfl
  · have h := congrArg Over.Hom.left ((hσ _ _ _ _).1 ((h0 (rep i.1) (rep i.2)).push ν hr hν))
    rw [Over.comp_left, ObjPull.toUnit_left'] at h
    exact h.trans (congrArg (· ≫ _) (Category.id_comp r))
end GlobalTheory
