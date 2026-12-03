-- Prove2me | Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
-- name    : Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T05:12:06.0032+00:00
-- url     : https://prove2.me/theorems/952dbd28-db59-5542-8ed2-de8ed8a5f4c9
-- title:
--   Cech Modules Functor Short Exact Of Is Affine Open
-- statement:
--   Definitions and structural lemmas for Cech Modules Functor Short Exact Of Is Affine Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean

import Mathlib
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5c.hex_fb.Thm_GlobalTheory_Flasque_injectiveShortComplex_shortExact
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_48.hex_80.Thm_GlobalTheory_SheafLES_equivZero_res
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_aa.hex_52.Thm_GlobalTheory_SheafLES_res_map
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_6a.hex_a6.Thm_GlobalTheory_cechHEquivCohOn_map
import Theorems.hex_cc.hex_29.Thm_GlobalTheory_cohOn_res_map
import Theorems.hex_5a.hex_72.Thm_GlobalTheory_homologyMap_cechClass
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_8f.hex_f2.Thm_GlobalTheory_sectionsOn_res_map
import Theorems.hex_d6.hex_11.Thm_P2M_GlobalTheory_Flasque_subsingleton_H__of_injective_53c598f24470
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_70.hex_b0.Thm_P2M_GlobalTheory_SheafLES___res_2b8f5cf68032
import Theorems.hex_58.hex_77.Thm_P2M_GlobalTheory_SheafLES___surjective_of_subsingleton_5836d34aca61
import Theorems.hex_06.hex_4a.Thm_P2M_GlobalTheory_SheafLES_exact__24269ba80ece
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_f9.hex_e8.Thm_P2M_GlobalTheory_cohOn_exact__c8d68170d18d
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60


set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe w t v u
noncomputable section
namespace GlobalTheory
section Cech
variable {X : Scheme.{u}} {ι : Type} {V : X.Opens} {U : ι → X.Opens}
theorem cechAcyclicMod_of_isAffineOpen
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (cechOpen V U s))
    (F : X.Modules) [F.IsQuasicoherent] : CechAcyclicMod V U F :=
  fun s hs q => cohOn.subsingleton_of_isAffineOpen F (hU s hs) q.succ_pos
theorem isAffineOpen_cechOpen_of_le (h : ∀ i, U i ≤ V)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (⨅ i ∈ s, U i)) (s : Finset ι)
    (hs : s.Nonempty) : IsAffineOpen (cechOpen V U s) := by
  rw [cechOpen_of_nonempty h hs]
  exact hU s hs
section Comparison
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] [LinearOrder ι] [Finite ι]
  (hc : ⨆ i, U i = ⊤) (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (⨅ i ∈ s, U i))
omit [LinearOrder ι] [Finite ι] in
include hU in

theorem cechAcyclicMod_top_of_isAffineOpen (F : X.Modules) [F.IsQuasicoherent] :
    CechAcyclicMod ⊤ U F :=
  cechAcyclicMod_of_isAffineOpen (isAffineOpen_cechOpen_of_le (fun _ => le_top) hU) F
def cechHEquivCoh (F : X.Modules) [F.IsQuasicoherent] (n : ℕ) :
    cechH R F ⊤ U n ≃ₗ[R] coh F n :=
  cechHEquivCohOn R hc.ge (cechAcyclicMod_top_of_isAffineOpen hU F) n
end Comparison
end Cech
section Affine
variable {X : Scheme.{u}} (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)]
end Affine
section DirectSum
open DirectSum
variable {X : Scheme.{u}} {κ : Type w} [DecidableEq κ] {F : κ → X.Modules} {c : Cofan F}
  (hc : IsColimit c)
def cofanProj (k : κ) : c.pt ⟶ F k :=
  Cofan.IsColimit.desc hc fun j => if h : j = k then eqToHom (congrArg F h) else 0
theorem inj_cofanProj (k : κ) : c.inj k ≫ cofanProj hc k = 𝟙 _ := by
  rw [cofanProj, Cofan.IsColimit.fac, dif_pos rfl, eqToHom_refl]
theorem inj_cofanProj_of_ne {j k : κ} (h : j ≠ k) : c.inj j ≫ cofanProj hc k = 0 := by
  rw [cofanProj, Cofan.IsColimit.fac, dif_neg h]
theorem inj_comp_sum_cofanProj {T : Finset κ} {j : κ} (hj : j ∈ T) :
    c.inj j ≫ ∑ k ∈ T, cofanProj hc k ≫ c.inj k = c.inj j := by
  rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem j hj]
  · rw [← Category.assoc, inj_cofanProj, Category.id_comp]
  · intro k _ hk
    rw [← Category.assoc, inj_cofanProj_of_ne hc hk.symm, zero_comp]
theorem exists_finset_sum_cofanProj_app [Small.{u} κ] [∀ k, (F k).IsQuasicoherent] {W : X.Opens}
    (hW : IsAffineOpen W) (s : Γ(c.pt, W)) : ∃ T : Finset κ, ∀ T', T ⊆ T' →
      (∑ k ∈ T', cofanProj hc k ≫ c.inj k).app W s = s := by
  let N : Submodule Γ(X, W) Γ(c.pt, W) :=
    { carrier := {s | ∃ T : Finset κ, ∀ T', T ⊆ T' →
        QCoh.appLinear (∑ k ∈ T', cofanProj hc k ≫ c.inj k) W s = s}
      add_mem' := by
        rintro a b ⟨A, hA⟩ ⟨B, hB⟩
        exact ⟨A ∪ B, fun T h => by
          rw [map_add, hA T (Finset.subset_union_left.trans h),
            hB T (Finset.subset_union_right.trans h)]⟩
      zero_mem' := ⟨∅, fun _ _ => map_zero _⟩
      smul_mem' := by
        rintro r a ⟨A, hA⟩
        exact ⟨A, fun T h => by rw [map_smul, hA T h]⟩ }
  have := QCoh.preservesColimit_sections hW (Discrete.functor F)
  have h0 : (ModuleCat.ofHom N.mkQ : ((QCoh.sections W).mapCocone c).pt ⟶ _) = 0 := by
    refine (isColimitOfPreserves (QCoh.sections W) hc).hom_ext fun j => ?_
    refine Eq.trans (ModuleCat.hom_ext (LinearMap.ext fun x => ?_)) comp_zero.symm
    refine (Submodule.Quotient.mk_eq_zero N).2 ⟨{j.as}, fun T hT => ?_⟩
    exact congr(($(inj_comp_sum_cofanProj hc (hT (Finset.mem_singleton_self j.as)))).app W x)
  exact (Submodule.Quotient.mk_eq_zero N).1 congr(($h0).hom s)
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] (V : X.Opens) (n : ℕ)
variable (c) in

def cohOn.directSumMap : (⨁ k, cohOn (F k) V n) →ₗ[R] cohOn c.pt V n :=
  DirectSum.toModule R κ _ fun k => cohOn.map R (c.inj k) V n
variable (c) in

@[simp]
theorem cohOn.directSumMap_lof (k : κ) (x : cohOn (F k) V n) :
    cohOn.directSumMap c R V n (DirectSum.lof R κ (fun k => cohOn (F k) V n) k x) =
      cohOn.map R (c.inj k) V n x :=
  DirectSum.toModule_lof (M := fun k => cohOn (F k) V n) R k x
include hc in

theorem cohOn.directSumMap_injective : Function.Injective (cohOn.directSumMap c R V n) := by
  have key (j : κ) : cohOn.map R (cofanProj hc j) V n ∘ₗ cohOn.directSumMap c R V n =
      DirectSum.component R κ (fun k => cohOn (F k) V n) j := by
    refine DirectSum.linearMap_ext _ fun k => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, cohOn.directSumMap_lof, cohOn.map_map]
    by_cases h : k = j
    · subst h
      rw [inj_cofanProj, cohOn.map_id, DirectSum.component.lof_self, LinearMap.id_apply]
    · rw [inj_cofanProj_of_ne hc h, cohOn.map_zero_hom, DirectSum.component.of, dif_neg h,
        LinearMap.zero_apply]
  intro x y hxy
  refine DirectSum.ext_component R fun j => ?_
  rw [← key j, LinearMap.comp_apply, LinearMap.comp_apply, hxy]
variable {V} [Small.{u} κ] [∀ k, (F k).IsQuasicoherent]
include hc in

theorem cohOn.directSumMap_bijective {ι : Type} [Finite ι] {U : ι → X.Opens} (hV : V ≤ ⨆ i, U i)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (cechOpen V U s)) :
    Function.Bijective (cohOn.directSumMap c R V n) := by
  refine ⟨cohOn.directSumMap_injective hc R V n, fun x => ?_⟩
  cases nonempty_fintype ι
  letI : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  haveI : c.pt.IsQuasicoherent := QCoh.isQuasicoherent_of_isColimit hc
  have ha := cechAcyclicMod_of_isAffineOpen hU c.pt
  obtain ⟨y, rfl⟩ := (cechHEquivCohOn R hV ha n).surjective x
  obtain ⟨z, rfl⟩ := cechClass_surjective (cechCube R c.pt V U) n y
  choose T hT using fun s : {s : Finset ι // s.card = n + 1} =>
    exists_finset_sum_cofanProj_app hc (hU s.1 (Finset.card_pos.1 (by have := s.2; omega)))
      (sectionsOn.toΓ c.pt _ (z.1 s))
  have h := cechHEquivCohOn_map R hV ha ha
    (∑ k ∈ Finset.univ.biUnion T, cofanProj hc k ≫ c.inj k) n (cechClass (cechCube R c.pt V U) n z)
  have hz : (cechHMap R V U (∑ k ∈ Finset.univ.biUnion T, cofanProj hc k ≫ c.inj k) n).hom
      (cechClass (cechCube R c.pt V U) n z) = cechClass (cechCube R c.pt V U) n z :=
    homologyMap_cechClass (cechCubeMap R V U _) n z z (funext fun s =>
      hT s _ (Finset.subset_biUnion_of_mem T (Finset.mem_univ s)))
  rw [hz, cohOn.map_sum_hom, LinearMap.sum_apply] at h
  refine ⟨∑ k ∈ Finset.univ.biUnion T, DirectSum.lof R κ (fun k => cohOn (F k) V n) k
    (cohOn.map R (cofanProj hc k) V n
      (cechHEquivCohOn R hV ha n (cechClass (cechCube R c.pt V U) n z))), Eq.trans ?_ h.symm⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [cohOn.directSumMap_lof, cohOn.map_map]
variable (F) [HasCoproduct F]
def coh.sigmaEquiv {ι : Type} [Finite ι] {U : ι → X.Opens} (hcov : ⨆ i, U i = ⊤)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (⨅ i ∈ s, U i)) :
    (⨁ k, coh (F k) n) ≃ₗ[R] coh (∐ F) n :=
  LinearEquiv.ofBijective (cohOn.directSumMap (Cofan.mk (∐ F) (Sigma.ι F)) R ⊤ n)
    (cohOn.directSumMap_bijective (coproductIsCoproduct F) R n hcov.ge
      (isAffineOpen_cechOpen_of_le (fun _ => le_top) hU))
end DirectSum
section Disjoint
open SheafLES in

theorem SheafLES.pi_res_bijective_of_disjoint {T : TopCat.{u}} {κ : Type w} {V : Opens T}
    {U : κ → Opens T} (h : ∀ i, U i ≤ V) (hc : V ≤ ⨆ i, U i)
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) (n : ℕ) :
    Function.Bijective fun (x : Sheaf.H'.{u} F n V) (i : κ) => res F n (homOfLE (h i)) x := by
  induction n generalizing F with
  | zero =>
    constructor
    · intro x y hxy
      apply (equivZero F V).injective
      refine TopCat.Sheaf.eq_of_locally_eq' (X := T) F U V (fun i => homOfLE (h i)) hc _ _
        fun i => ?_
      exact (equivZero_res _ x).symm.trans
        ((congrArg _ (congrFun hxy i)).trans (equivZero_res _ y))
    · intro y
      obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' (X := T) F U V
        (fun i => homOfLE (h i)) hc (fun i => equivZero F (U i) (y i)) fun i j => by
          by_cases hij : i = j
          · subst hij
            rfl
          · haveI : Subsingleton (F.obj.obj (op (U i ⊓ U j))) :=
              AddCommGrpCat.subsingleton_of_isZero
                (TopCat.Sheaf.isTerminalOfEqEmpty F (hd hij).eq_bot).isZero
            exact Subsingleton.elim (α := F.obj.obj (op (U i ⊓ U j))) _ _
      refine ⟨(equivZero F V).symm s, funext fun i => (equivZero F (U i)).injective ?_⟩
      rw [equivZero_res, AddEquiv.apply_symm_apply]
      exact hs i
  | succ n ih =>
    have hS := Flasque.injectiveShortComplex_shortExact F
    have inj : Injective (Flasque.injectiveShortComplex F).X₂ :=
      inferInstanceAs (Injective (Injective.under F))
    have hδ (W : Opens T) := δ_surjective_of_subsingleton.{u} hS n W
      (Flasque.subsingleton_H'_of_injective _ n W)
    constructor
    · have key (z) (hz : ∀ i, δ.{u} hS n (U i) (res _ n (homOfLE (h i)) z) = 0) :
          δ.{u} hS n V z = 0 := by
        choose w hw using fun i => (exact₃ hS n (U i) _).1 (hz i)
        obtain ⟨w₀, rfl⟩ := (ih _).2 w
        have : map (Flasque.injectiveShortComplex F).g n V w₀ = z :=
          (ih _).1 (funext fun i => (res_map _ n _ w₀).trans (hw i))
        rw [← this, δ_map]
      intro x y hxy
      obtain ⟨x, rfl⟩ := hδ V x
      obtain ⟨y, rfl⟩ := hδ V y
      rw [← sub_eq_zero, ← map_sub]
      refine key _ fun i => ?_
      rw [map_sub, map_sub, ← δ_res, ← δ_res, sub_eq_zero]
      exact congrFun hxy i
    · intro y
      choose z hz using fun i => hδ (U i) (y i)
      obtain ⟨z₀, rfl⟩ := (ih _).2 z
      exact ⟨δ hS n V z₀, funext fun i => (δ_res hS n _ z₀).trans (hz i)⟩
variable {X : Scheme.{u}} (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] {κ : Type w}
  {V : X.Opens} {U : κ → X.Opens}
theorem cohOn.pi_res_bijective_of_disjoint (h : ∀ i, U i ≤ V) (hc : V ≤ ⨆ i, U i)
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) (F : X.Modules) (n : ℕ) :
    Function.Bijective (LinearMap.pi fun i => cohOn.res R F (h i) n) :=
  SheafLES.pi_res_bijective_of_disjoint (T := X.toPresheafedSpace.carrier) h hc hd
    ((toAbSheaf X).obj F) n
def coh.disjointEquiv (hc : ⨆ i, U i = ⊤) (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (F : X.Modules) (n : ℕ) : coh F n ≃ₗ[R] ∀ i, cohOn F (U i) n :=
  LinearEquiv.ofBijective _ (cohOn.pi_res_bijective_of_disjoint R (fun _ => le_top) hc.ge hd F n)
variable {Y : κ → Scheme.{u}} (j : ∀ i, Y i ⟶ X) [∀ i, IsOpenImmersion (j i)]
  [∀ i, Algebra R Γ(Y i, ⊤)]
  (hj : ∀ i r, (j i).appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(Y i, ⊤) r)
  (hc : ⨆ i, (j i).opensRange = ⊤)
  (hd : Pairwise fun a b => Disjoint (j a).opensRange (j b).opensRange)
def coh.disjointRestrictEquiv (F : X.Modules) (n : ℕ) :
    coh F n ≃ₗ[R] ∀ i, coh (F.restrict (j i)) n :=
  (coh.disjointEquiv R hc hd F n).trans (LinearEquiv.piCongrRight fun i =>
    cohOn.restrictEquiv R (hj i) F (j i).image_top_eq_opensRange n)
end Disjoint
end GlobalTheory


