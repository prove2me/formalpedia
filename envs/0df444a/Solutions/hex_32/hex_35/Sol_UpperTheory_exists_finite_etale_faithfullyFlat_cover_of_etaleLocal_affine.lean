-- Prove2me | solution 1 for UpperTheory.exists_finite_etale_faithfullyFlat_cover_of_etaleLocal_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:43:07.429139+00:00
-- url     : https://prove2.me/submissions/cdd16a8f-9af6-4dbd-a3d0-124b9dc8fa1c

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_aa.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCoverStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_21.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLiftStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_95.hex_db.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsFiniteEtaleFaithfullyFlatCoverOfEtaleLocal
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_T_etaleLocally_iff_affine_etale_point_cover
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


section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC TensorProduct
private lemma exists_local (A : Type) [CommRing A]
    (P : ∀ V : Scheme.{0}, (V ⟶ Spec (CommRingCat.of A)) → Prop)
    (hP : ∀ (V W : Scheme.{0}) (g : V ⟶ Spec (CommRingCat.of A)) (k : W ⟶ V), P V g → P W (k ≫ g))
    (V : Scheme.{0}) (g : V ⟶ Spec (CommRingCat.of A)) (hV : IsAffine V) (hg : Etale g)
    (hPV : P V g) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B), Algebra.Etale A B ∧
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap A B))) = Set.range g ∧
      P (Spec (CommRingCat.of B)) (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  haveI := hg
  let φ : CommRingCat.of A ⟶ Γ(V, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.appTop
  letI : Algebra A Γ(V, ⊤) := φ.hom.toAlgebra
  have hg' : g = V.isoSpec.hom ≫ Spec.map φ := by
    rw [Scheme.isoSpec_hom, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
      Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have hinv : Spec.map φ = V.isoSpec.inv ≫ g := by
    rw [hg', Iso.inv_hom_id_assoc]
  have hmap : Spec.map (CommRingCat.ofHom (algebraMap A Γ(V, ⊤))) = Spec.map φ := rfl
  refine ⟨Γ(V, ⊤), inferInstance, inferInstance, ?_, ?_, ?_⟩
  · have he : Etale (Spec.map φ) := by
      rw [hinv]
      infer_instance
    exact RingHom.etale_algebraMap.mp (HasRingHomProperty.Spec_iff.mp he)
  · rw [hmap, hg']
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨V.isoSpec.inv z, by simp⟩
    · rintro ⟨z, rfl⟩
      exact ⟨V.isoSpec.hom z, rfl⟩
  · rw [hmap, hinv]
    exact hP V _ g V.isoSpec.inv hPV
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC TensorProduct
namespace UpperTheory
theorem _root_.solution :
    ∀ (A : Type) [CommRing A] (P : ∀ V : Scheme.{0}, (V ⟶ Spec (CommRingCat.of A)) → Prop),
        (∀ (V W : Scheme.{0}) (g : V ⟶ Spec (CommRingCat.of A)) (k : W ⟶ V), P V g → P W (k ≫ g)) →
        Loc (Spec (CommRingCat.of A)) P →
        ∃ (n : ℕ) (C : Fin n → Type) (_ : ∀ i, CommRing (C i)) (_ : ∀ i, Algebra A (C i)),
          Algebra.Etale A (∀ i, C i) ∧ Module.FaithfullyFlat A (∀ i, C i) ∧
          ∀ i, P (Spec (CommRingCat.of (C i))) (Spec.map (CommRingCat.ofHom (algebraMap A (C i)))) := by
  intro A _ P hP hL
  have hx := (GlobalTheory.T.etaleLocally_iff_affine_etale_point_cover _ P hP).1 hL
  choose V g hVa hge hxm hPx using hx
  have h1 := fun x => exists_local A P hP (V x) (g x) (hVa x) (hge x) (hPx x)
  choose B iB aB hBe hBr hBP using h1
  letI : ∀ x, CommRing (B x) := iB
  letI : ∀ x, Algebra A (B x) := aB
  have hopen : ∀ x, IsOpen (Set.range (g x)) := fun x => by
    haveI := hge x
    exact IsOpenMap.isOpen_range (g x).isOpenMap
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => Set.range (g x)) hopen
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxm x⟩)
  let e : Fin t.card ≃ t := t.equivFin.symm
  haveI : ∀ i, Algebra.Etale A (B (e i)) := fun i => hBe _
  refine ⟨t.card, fun i => B (e i), fun i => inferInstance, fun i => inferInstance,
    inferInstance, ?_, fun i => hBP _⟩
  refine Module.FaithfullyFlat.of_comap_surjective fun p => ?_
  obtain ⟨x, hxt, hpx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
  obtain ⟨i, hi⟩ := e.surjective ⟨x, hxt⟩
  have hpi : p ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (B (e i))))) := by
    rw [hBr, hi]
    exact hpx
  obtain ⟨q, hq⟩ := hpi
  refine ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun j => B (e j)) i) q, ?_⟩
  rw [← hq]
  rfl
end UpperTheory
