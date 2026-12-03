-- Prove2me | solution 1 for UpperTheory.Cb.simplicial_chains_degree_zero_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T00:44:23.889052+00:00
-- url     : https://prove2.me/submissions/1cae153c-0081-42bc-8b05-2fbe21957e51

import Mathlib
import Definitions.hex_4d.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_FiltrationLevelBase
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_SimplicialChainsDegreeZeroInjective
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_80.hex_fd.Thm_LateralTheory_E_CechFiltPf_chains_isZero
import Theorems.hex_4a.hex_a0.Thm_LateralTheory_E_DiscLvlPf_cone_map_congr
import Theorems.hex_d3.hex_f1.Thm_LateralTheory_E_DiscLvlPf_sec_comm
import Theorems.hex_47.hex_d6.Thm_LateralTheory_E_FiltGenPf_desc_eta
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_cd.hex_39.Thm_P2M_LateralTheory_E_DiscLvlPf_pull_comp__1ec887d58bce
import Theorems.hex_51.hex_29.Thm_P2M_LateralTheory_E_DiscLvlPf_pull_id__fb3f23e15f92
import Theorems.hex_58.hex_33.Thm_P2M_LateralTheory_E_FiltGenPf___desc_f382b4c7b3ff
import Theorems.hex_a8.hex_20.Thm_P2M_LateralTheory_E_FiltGenPf___desc_fromSingle_c0dbec8c6a62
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
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
namespace UpperTheory.Cb.ConeApexLifts
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
private lemma ofHom_top_comp {K I : CochainComplex C ℤ} (k : ℤ) (hK : IsZero (K.X (k + 1))) {m q : ℤ}
    (hq : k + m = q) (x : Cochain K I m) :
    (Cochain.ofHom (top K k hK)).comp x (zero_add m) = Cochain.fromSingleMk (x.v k q hq) hq := by
  ext p q' hpq
  by_cases hp : p = k
  · subst hp
    obtain rfl : q' = q := by omega
    rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.fromSingleMk_v, top_f]
    rfl
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hp).eq_of_src _ _
private lemma inl_coneTop {K L I : CochainComplex C ℤ} (φ : K ⟶ L) (k : ℤ) (hK : IsZero (K.X (k + 1)))
    (hL : IsZero (L.X (k + 1))) {n : ℤ} (z : Cochain (mappingCone φ) I n) :
    (mappingCone.inl ((singleFunctor C k).map (φ.f k))).comp
        ((Cochain.ofHom (coneTop φ k hK hL)).comp z (zero_add n)) (show -1 + n = n - 1 by omega) =
      Cochain.fromSingleMk (((mappingCone.inl φ).comp z (show -1 + n = n - 1 by omega)).v k (k + (n - 1)) rfl) rfl := by
  rw [← Cochain.comp_assoc_of_second_is_zero_cochain, coneTop, mappingCone.map, mappingCone.inl_desc,
    Cochain.comp_assoc_of_first_is_zero_cochain, ofHom_top_comp k hK rfl]
private lemma inr_coneTop {K L I : CochainComplex C ℤ} (φ : K ⟶ L) (k : ℤ) (hK : IsZero (K.X (k + 1)))
    (hL : IsZero (L.X (k + 1))) {n : ℤ} (z : Cochain (mappingCone φ) I n) :
    (Cochain.ofHom (mappingCone.inr ((singleFunctor C k).map (φ.f k)))).comp
        ((Cochain.ofHom (coneTop φ k hK hL)).comp z (zero_add n)) (zero_add n) =
      Cochain.fromSingleMk (((Cochain.ofHom (mappingCone.inr φ)).comp z (zero_add n)).v k (k + n) rfl) rfl := by
  rw [← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp, coneTop, mappingCone.map,
    mappingCone.inr_desc, Cochain.ofHom_comp, Cochain.comp_assoc_of_first_is_zero_cochain,
    ofHom_top_comp k hL rfl]
open LateralTheory.E.FiltGenPf in
private lemma lift_of_top {K L I : CochainComplex C ℤ} (φ : K ⟶ L) (k n : ℤ)
    (hK : ∀ p, k < p → IsZero (K.X p)) (hL : ∀ p, k < p → IsZero (L.X p))
    (z : Cochain (mappingCone φ) I n)
    (c₀ : Cochain (mappingCone ((singleFunctor C k).map (φ.f k))) I (n - 1))
    (h : (Cochain.ofHom (coneTop φ k (hK _ (by omega)) (hL _ (by omega)))).comp z (zero_add n) =
      δ (n - 1) n c₀) :
    ∃ c : Cochain (mappingCone φ) I (n - 1), V φ (k - 1) n (z - δ (n - 1) n c) := by
  obtain ⟨a, ha⟩ := Cochain.fromSingleMk_surjective
    ((mappingCone.inl ((singleFunctor C k).map (φ.f k))).comp c₀ (show -1 + (n - 1) = n - 1 - 1 by omega))
    (k + (n - 1 - 1)) rfl
  obtain ⟨b, hb⟩ := Cochain.fromSingleMk_surjective
    ((Cochain.ofHom (mappingCone.inr ((singleFunctor C k).map (φ.f k)))).comp c₀ (zero_add (n - 1)))
    (k + (n - 1)) rfl
  have hc : δ (n - 1) n c₀ = mappingCone.descCochain ((singleFunctor C k).map (φ.f k))
      (Cochain.fromSingleMk (a ≫ I.d (k + (n - 1 - 1)) (k + (n - 1)) + n.negOnePow • (φ.f k ≫ b))
        (show k + (n - 1) = k + (n - 1) from rfl))
      (Cochain.fromSingleMk (b ≫ I.d (k + (n - 1)) (k + n)) (show k + n = k + n from rfl)) (by omega) := by
    rw [desc_eta ((singleFunctor C k).map (φ.f k)) (show n - 1 - 1 + 1 = n - 1 by omega) c₀, ← ha, ← hb]
    exact δ_desc_fromSingle k (φ.f k) (show n - 1 + 1 = n by omega) a b (by omega) rfl rfl
  have e1 := inl_coneTop φ k (hK _ (by omega)) (hL _ (by omega)) z
  rw [h, hc, mappingCone.inl_descCochain] at e1
  have e2 := inr_coneTop φ k (hK _ (by omega)) (hL _ (by omega)) z
  rw [h, hc, mappingCone.inr_descCochain] at e2
  have f1 := congrArg (Cochain.fromSingleEquiv (show k + (n - 1) = k + (n - 1) from rfl)) e1
  have f2 := congrArg (Cochain.fromSingleEquiv (show k + n = k + n from rfl)) e2
  simp only [Cochain.fromSingleEquiv_fromSingleMk] at f1 f2
  refine ⟨mappingCone.descCochain φ (Cochain.single a (n - 1 - 1)) (Cochain.single b (n - 1)) (by omega), ?_, ?_⟩
  · intro p q hpq hp
    rcases eq_or_lt_of_le (show k ≤ p by omega) with rfl | hkp
    · obtain rfl : q = k + (n - 1) := by omega
      rw [Cochain.comp_sub, δ_desc φ (by omega) (by omega), mappingCone.inl_descCochain,
        Cochain.sub_v, Cochain.add_v, Cochain.units_smul_v,
        δ_v (n - 1 - 1) (n - 1) (by omega) _ k (k + (n - 1)) hpq (k + (n - 1 - 1)) (k + 1) (by omega) rfl,
        Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
        Cochain.single_v_eq_zero a _ (k + 1) _ _ (by omega), Cochain.single_v, Cochain.single_v, ← f1]
      simp
    · exact (hK p hkp).eq_of_src _ _
  · intro p q hpq hp
    rcases eq_or_lt_of_le (show k ≤ p by omega) with rfl | hkp
    · obtain rfl : q = k + n := by omega
      rw [Cochain.comp_sub, δ_desc φ (by omega) (by omega), mappingCone.inr_descCochain,
        Cochain.sub_v,
        δ_v (n - 1) n (by omega) _ k (k + n) hpq (k + (n - 1)) (k + 1) (by omega) rfl,
        Cochain.single_v_eq_zero b _ (k + 1) _ _ (by omega), Cochain.single_v, ← f2]
      simp
    · exact (hL p hkp).eq_of_src _ _
section Host
open AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC LateralTheory.E.DiscLvlPf
variable (R : Type) [CommRing R]
private lemma pull_cone_injective {K₁ L₁ K₂ L₂ : Cx R} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (u : K₁ ⟶ K₂) (v : L₁ ⟶ L₂)
    [IsIso u] [IsIso v] (c : φ₁ ≫ v = u ≫ φ₂) (F : Shv R) (n : ℤ) :
    Function.Injective (HK.pull R (mappingCone.map φ₁ φ₂ u v c) F n) := by
  have c' : φ₂ ≫ inv v = inv u ≫ φ₁ := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← c, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hT : mappingCone.map φ₂ φ₁ (inv u) (inv v) c' ≫ mappingCone.map φ₁ φ₂ u v c = 𝟙 _ := by
    rw [← mappingCone.map_comp, cone_map_congr R φ₂ φ₂ _ (by rw [Category.id_comp, Category.comp_id])
      (IsIso.inv_hom_id u) (IsIso.inv_hom_id v)]
    exact mappingCone.map_id φ₂
  intro x y hxy
  have := congrArg (HK.pull R (mappingCone.map φ₂ φ₁ (inv u) (inv v) c') F n) hxy
  rwa [← pull_comp', ← pull_comp', hT, pull_id', pull_id'] at this
private lemma lvl_isIso {Z : PSh} {X : Spc} (a : disc.obj Z ⟶ X) (ha : IsIso (a.app (op ⦋0⦌))) :
    IsIso (lvl R a) := by
  have e : lvl R a ≫ (e0 R X).hom = (free R).map (a.app (op ⦋0⦌)) := by
    have := etale_discrete_chains_degree_zero_iso_free_naturality R a
    simp only [lvl, Category.assoc, this]
    exact Iso.inv_hom_id_assoc (e0d R Z) _
  have : IsIso (lvl R a ≫ (e0 R X).hom) := by rw [e]; infer_instance
  exact IsIso.of_isIso_comp_right _ (e0 R X).hom
private lemma lvl_comm {Z' Z : PSh} {X' X : Spc} (g : X' ⟶ X) (h : Z' ⟶ Z) (a : disc.obj Z ⟶ X)
    (b : disc.obj Z' ⟶ X') (comm : disc.map h ≫ a = b ≫ g) :
    (free R).map h ≫ lvl R a = lvl R b ≫ ((chains R).map g).f 0 := by
  have e : (free R).map h ≫ (e0d R Z).inv = (e0d R Z').inv ≫ ((chains R).map (disc.map h)).f 0 := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← etale_discrete_simplicial_chains_degree_zero_iso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [lvl, Category.assoc]
  rw [← Category.assoc, e, Category.assoc, ← HomologicalComplex.comp_f, ← Functor.map_comp, comm,
    Functor.map_comp, HomologicalComplex.comp_f]
private lemma sec_chains {Z : PSh} {X : Spc} (a : disc.obj Z ⟶ X) (hX : IsZero (((chains R).obj X).X (0 + 1))) :
    sec R Z ≫ (chains R).map a =
      (singleFunctor (Shv R) 0).map (lvl R a) ≫ top ((chains R).obj X) 0 hX := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, top_f]
  change _ = ((HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) 0).map (lvl R a)).f 0 ≫ _
  simp only [sec, HomologicalComplex.mkHomFromSingle_f, HomologicalComplex.single_map_f_self,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl
end Host
end UpperTheory.Cb.ConeApexLifts
end
end

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
  LateralTheory.E.LeafGhostCut LateralTheory.E.DiscLvlPf UpperTheory.Cb.ConeApexLifts
namespace UpperTheory.Cb
theorem _root_.solution :
    LateralTheory.E.t_E3Cut.Coprod → LateralTheory.E.FiltrationLevelBase.Step0 := by
  intro _ R _ F n Z' Z X' X g h a b comm ha hb z hz
  have hK : ∀ p : ℤ, 0 < p → IsZero (((chains R).obj X').X p) := LateralTheory.E.CechFiltPf.chains_isZero R X'
  have hL : ∀ p : ℤ, 0 < p → IsZero (((chains R).obj X).X p) := LateralTheory.E.CechFiltPf.chains_isZero R X
  have hK1 := hK (0 + 1) (by omega)
  have hL1 := hL (0 + 1) (by omega)
  have := lvl_isIso R a ha
  have := lvl_isIso R b hb
  have cT : (singleFunctor (Shv R) 0).map ((free R).map h) ≫ (singleFunctor (Shv R) 0).map (lvl R a) =
      (singleFunctor (Shv R) 0).map (lvl R b) ≫ (singleFunctor (Shv R) 0).map (((chains R).map g).f 0) := by
    rw [← Functor.map_comp, ← Functor.map_comp, lvl_comm R g h a b comm]
  have hsq : mappingCone.map _ _ (sec R Z') (sec R Z) (sec_comm R h) ≫ rmap R g (disc.map h) b a comm =
      mappingCone.map _ _ _ _ cT ≫ coneTop ((chains R).map g) 0 hK1 hL1 := by
    rw [rmap, coneTop, ← mappingCone.map_comp, ← mappingCone.map_comp]
    exact cone_map_congr R _ _ _ _ (sec_chains R b hK1) (sec_chains R a hL1)
  have hz' : HK.pull R (rmap R g (disc.map h) b a comm) F n (CohomologyClass.mk z) = 0 := hz
  have h1 : HK.pull R (coneTop ((chains R).map g) 0 hK1 hL1) F n (CohomologyClass.mk z) = 0 := by
    have h2 := (pull_comp' R (mappingCone.map _ _ (sec R Z') (sec R Z) (sec_comm R h))
      (rmap R g (disc.map h) b a comm) F n (CohomologyClass.mk z)).trans
        ((congrArg _ hz').trans (map_zero _))
    apply pull_cone_injective R _ _ _ _ cT F n
    rw [map_zero]
    exact (pull_comp' R _ _ F n _).symm.trans
      ((congrArg (fun t => HK.pull R t F n (CohomologyClass.mk z)) hsq.symm).trans h2)
  change CohomologyClass.mk (zcomp (Cocycle.ofHom (coneTop ((chains R).map g) 0 hK1 hL1)) z (zero_add n)) = 0 at h1
  rw [CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff _ (n - 1) (by omega)] at h1
  obtain ⟨c₀, hc₀⟩ := h1
  obtain ⟨c, hc⟩ := lift_of_top ((chains R).map g) 0 n hK hL
    (z : Cochain (mappingCone ((chains R).map g)) (res R F) n) c₀ hc₀.symm
  have e : (0 : ℤ) - 1 = -1 := by norm_num
  rw [e] at hc
  exact ⟨c, hc⟩
end UpperTheory.Cb
