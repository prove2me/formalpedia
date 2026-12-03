-- Prove2me | Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
-- name    : Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T05:12:18.080163+00:00
-- url     : https://prove2.me/theorems/a897bf06-863c-55be-a6ce-2e273e258a55
-- title:
--   Finite Coh Pushforward Iff Of Is Closed Immersion
-- statement:
--   Definitions and structural lemmas for Finite Coh Pushforward Iff Of Is Closed Immersion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/FiniteCohPushforwardIffOfIsClosedImmersion.lean

import Mathlib
import Definitions.hex_47.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SumNegOnePowFinrankEqZero
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding
import Definitions.hex_87.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SubsingletonOfSheafPullback
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_05.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMvPolynomialOfIteratedBackwardDifferenceVa
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Theorems.hex_b1.hex_04.Thm_GlobalTheory_CechPic_cls_div
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d6.hex_93.Thm_GlobalTheory_LB_nonempty_iso_of_lbIso
import Theorems.hex_34.hex_70.Thm_GlobalTheory_QCoh_IsFiniteQC_of_iso
import Theorems.hex_fc.hex_8b.Thm_GlobalTheory_QCoh_IsFlatOver_of_iso
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_95.hex_b0.Thm_GlobalTheory_QCoh_res_res
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_81.hex_b0.Thm_GlobalTheory_SheafPull_higherDirectImagesVanish_of_basis
import Theorems.hex_74.hex_24.Thm_GlobalTheory_SheafPull_pull_id
import Theorems.hex_a6.hex_86.Thm_GlobalTheory_SheafPull_pushComparison_map
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_cc.hex_05.Thm_GlobalTheory_Twist_isQuasicoherent_twist
import Theorems.hex_41.hex_06.Thm_GlobalTheory_Twist_nonempty_iso_of_lbIso
import Theorems.hex_0b.hex_9d.Thm_GlobalTheory_Twist_nonempty_twistTwistIso
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_f9.hex_01.Thm_GlobalTheory_bwdDiff_apply
import Theorems.hex_af.hex_33.Thm_GlobalTheory_finsum_neg_one_pow_hdim_eq_sum
import Theorems.hex_0a.hex_f2.Thm_GlobalTheory_hdim_congr
import Theorems.hex_bc.hex_77.Thm_GlobalTheory_hdim_def
import Theorems.hex_43.hex_82.Thm_GlobalTheory_multiDiff_comap
import Theorems.hex_65.hex_58.Thm_GlobalTheory_multiDiff_cons
import Theorems.hex_1c.hex_06.Thm_GlobalTheory_multiDiff_const
import Theorems.hex_1a.hex_a7.Thm_GlobalTheory_multiDiff_translate
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_78.hex_1e.Thm_P2M_GlobalTheory_cohOn_toH__smul_89e6e45ccfe4
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div
import Theorems.hex_5c.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_mem_of_cover
import Theorems.hex_24.hex_af.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_cocycle
import Theorems.hex_9a.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_g_self
import Theorems.hex_d3.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_res
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Chi
variable {X Y : Scheme.{u}} (k : Type v) [Field k] [Algebra k Γ(X, ⊤)]
structure FiniteCoh (F : X.Modules) : Prop where

  finite : ∀ n, Module.Finite k (coh F n)

  eventually_zero : ∃ N, ∀ n, N ≤ n → Subsingleton (coh F n)
def chi (F : X.Modules) : ℤ := ∑ᶠ n, (-1 : ℤ) ^ n * hdim k F n
variable {F G : X.Modules}
theorem chi_eq_sum_range (N : ℕ) (hN : ∀ n, N ≤ n → Subsingleton (coh F n)) :
    chi k F = ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * hdim k F n :=
  finsum_neg_one_pow_hdim_eq_sum k F N hN
theorem chi_eq_hdim_zero (h : ∀ n, 0 < n → Subsingleton (coh F n)) : chi k F = hdim k F 0 := by
  rw [chi_eq_sum_range k 1 h]; simp
theorem chi_congr (e : F ≅ G) : chi k F = chi k G :=
  finsum_congr fun n ↦ by rw [hdim_congr k n e]
theorem chi_eq_of_linearEquiv [Algebra k Γ(Y, ⊤)] {H : Y.Modules}
    (e : ∀ n, coh F n ≃ₗ[k] coh H n) : chi k F = chi k H :=
  finsum_congr fun n ↦ by rw [hdim_def, hdim_def, (e n).finrank_eq]
variable {k}
namespace FiniteCoh
theorem of_linearEquiv [Algebra k Γ(Y, ⊤)] {H : Y.Modules} (h : FiniteCoh k F)
    (e : ∀ n, coh F n ≃ₗ[k] coh H n) : FiniteCoh k H where
  finite n := have := h.finite n; Module.Finite.equiv (e n)
  eventually_zero :=
    have ⟨N, hN⟩ := h.eventually_zero
    ⟨N, fun n hn ↦ have := hN n hn; (e n).symm.injective.subsingleton⟩
theorem of_iso (h : FiniteCoh k F) (e : F ≅ G) : FiniteCoh k G :=
  h.of_linearEquiv fun n ↦ cohOn.mapIso k ⊤ n e
variable {S : ShortComplex X.Modules}
end FiniteCoh
section ShortExact
variable {S : ShortComplex X.Modules}
end ShortExact
section Pi
variable {ι : Type*} [Fintype ι] {E : ι → X.Modules}
end Pi
section Push
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] [Algebra R Γ(Y, ⊤)] (f : Y ⟶ X)
theorem pushforward_map_smulHom (H : Y.Modules) (r : Γ(X, ⊤)) :
    (Scheme.Modules.pushforward f).map (smulHom H (f.appTop r)) =
      smulHom ((Scheme.Modules.pushforward f).obj H) r := by
  ext U x
  change restrictGlobal Y (f ⁻¹ᵁ U) (f.appTop r) • (show Γ(H, f ⁻¹ᵁ U) from x) =
    f.app U (restrictGlobal X U r) • (show Γ(H, f ⁻¹ᵁ U) from x)
  congr 1
  exact (ConcreteCategory.congr_hom (f.naturality (homOfLE le_top : U ⟶ ⊤).op) r).symm
def pushH' (H : Y.Modules) (U : X.Opens) (n : ℕ) :
    Sheaf.H'.{u} ((toAbSheaf X).obj ((Scheme.Modules.pushforward f).obj H)) n U →+
      Sheaf.H'.{u} ((toAbSheaf Y).obj H) n (f ⁻¹ᵁ U) :=
  SheafPull.pushComparison.{u, u} f.base ((toAbSheaf Y).obj H) n U
theorem pushH'_map {H H' : Y.Modules} (φ : H ⟶ H') (U : X.Opens) (n : ℕ)
    (x : Sheaf.H'.{u} ((toAbSheaf X).obj ((Scheme.Modules.pushforward f).obj H)) n U) :
    pushH' f H' U n
        (SiteCoh.map ((toAbSheaf X).map ((Scheme.Modules.pushforward f).map φ)) n U x) =
      SiteCoh.map ((toAbSheaf Y).map φ) n (f ⁻¹ᵁ U) (pushH' f H U n x) :=
  SheafPull.pushComparison_map.{u, u} f.base ((toAbSheaf Y).map φ) n U x
def cohPushMap (hf : ∀ r : R, f.appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(Y, ⊤) r)
    (H : Y.Modules) (U : X.Opens) (n : ℕ) :
    cohOn ((Scheme.Modules.pushforward f).obj H) U n →ₗ[R] cohOn H (f ⁻¹ᵁ U) n where
  toFun x := (cohOn.toH' H _ n).symm (pushH' f H U n (cohOn.toH' _ U n x))
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    apply (cohOn.toH' H _ n).injective
    rw [RingHom.id_apply, cohOn.toH'_smul, cohOn.toH'_smul, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply, ← pushforward_map_smulHom, hf, pushH'_map]
variable (hf : ∀ r : R, f.appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(Y, ⊤) r)
theorem cohPushMap_bijective_of_isAffineHom [IsAffineHom f] (H : Y.Modules) [H.IsQuasicoherent]
    (U : X.Opens) (n : ℕ) : Function.Bijective (cohPushMap R f hf H U n) :=
  have h : Function.Bijective (pushH' f H U n) :=
    SheafPull.pushComparison_bijective.{u, u}
      (SheafPull.higherDirectImagesVanish_of_basis f.base ((toAbSheaf Y).obj H) fun _ x hx ↦
        have ⟨W, hW, hxW, hWV⟩ := QCoh.exists_affine_mem_le x hx
        ⟨W, hWV, hxW, fun _ hn ↦ cohOn.subsingleton_of_isAffineOpen H (hW.preimage f) hn⟩) n U
  (cohOn.toH' H _ n).symm.bijective.comp (h.comp (cohOn.toH' _ U n).bijective)
end Push
section PushField
variable [Algebra k Γ(Y, ⊤)] {f : Y ⟶ X}
  (hf : ∀ r : k, f.appTop (algebraMap k Γ(X, ⊤) r) = algebraMap k Γ(Y, ⊤) r) {H : Y.Modules}
theorem chi_pushforward_of_bijective (h : ∀ n, Function.Bijective (cohPushMap k f hf H ⊤ n)) :
    chi k ((Scheme.Modules.pushforward f).obj H) = chi k H :=
  chi_eq_of_linearEquiv k fun n ↦ .ofBijective _ (h n)
include hf
variable (H)
theorem chi_pushforward_of_isAffineHom [IsAffineHom f] [H.IsQuasicoherent] :
    chi k ((Scheme.Modules.pushforward f).obj H) = chi k H :=
  chi_pushforward_of_bijective hf (cohPushMap_bijective_of_isAffineHom k f hf H ⊤)
end PushField
abbrev algebraΓAlong (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] (f : Y ⟶ X) :
    Algebra R Γ(Y, ⊤) :=
  (f.appTop.hom.comp (algebraMap R Γ(X, ⊤))).toAlgebra
def unitToPush (f : Y ⟶ X) :
    structureModule X ⟶ (Scheme.Modules.pushforward f).obj (structureModule Y) :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
theorem isIso_unitToPush (f : Y ⟶ X) (h : ∀ U, Function.Bijective (f.app U)) :
    IsIso (unitToPush f) :=
  Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun U ↦
    (ConcreteCategory.isIso_iff_bijective _).2 (h U)
instance isIso_unitToPush_of_isIso (f : Y ⟶ X) [IsIso f] : IsIso (unitToPush f) :=
  isIso_unitToPush f fun U ↦ ConcreteCategory.bijective_of_isIso (f.app U)
end Chi
section Prod
open CechPic
variable {X Y : Scheme.{0}} {ι : Type} [Fintype ι]
def prodChart (L : ι → LB X) (j : ∀ i, (L i).ι) : X.Opens :=
  Finset.univ.inf fun i ↦ (L i).U (j i)
theorem prodChart_le (L : ι → LB X) (j : ∀ i, (L i).ι) (i : ι) : prodChart L j ≤ (L i).U (j i) :=
  Finset.inf_le (f := fun i ↦ (L i).U (j i)) (Finset.mem_univ i)
theorem mem_prodChart {L : ι → LB X} {j : ∀ i, (L i).ι} {x : X} :
    x ∈ prodChart L j ↔ ∀ i, x ∈ (L i).U (j i) := by
  rw [← SetLike.mem_coe, prodChart, Opens.coe_finset_inf]
  simp
def lbProd (L : ι → LB X) (n : ι → ℤ) : LB X where
  ι := ∀ i, (L i).ι
  U := prodChart L
  g j j' := ∏ i, res (inf_le_inf (prodChart_le L j i) (prodChart_le L j' i))
    ((L i).g (j i) (j' i)) ^ n i
open scoped Classical in

def lbInvProd (L : ι → LB X) (S : Finset ι) : LB X :=
  lbProd L fun i ↦ if i ∈ S then -1 else 0
theorem res_lbProd_g (L : ι → LB X) (n : ι → ℤ) (j j' : ∀ i, (L i).ι) {W : X.Opens}
    (h : W ≤ prodChart L j ⊓ prodChart L j') :
    res h ((lbProd L n).g j j') =
      ∏ i, res (h.trans (inf_le_inf (prodChart_le L j i) (prodChart_le L j' i)))
        ((L i).g (j i) (j' i)) ^ n i :=
  (map_prod _ _ _).trans (Finset.prod_congr rfl fun i _ ↦
    (map_zpow _ _ _).trans (congrArg (· ^ n i) (Semi.LB.res_res _ _ _)))
theorem gm_lbProd_g (L : ι → LB X) (n : ι → ℤ) (r : Y ⟶ X) (y : Y) (j j' : ∀ i, (L i).ι)
    (hj : r y ∈ prodChart L j) (hj' : r y ∈ prodChart L j') :
    gm r y (prodChart L j ⊓ prodChart L j') ((lbProd L n).g j j') =
      ∏ i, gm r y _ ((L i).g (j i) (j' i)) ^ n i :=
  (map_prod _ _ _).trans (Finset.prod_congr rfl fun i _ ↦ (map_zpow _ _ _).trans
    (congrArg (· ^ n i) (gm_res r y _ (show r y ∈ prodChart L j ⊓ prodChart L j' from ⟨hj, hj'⟩) _)))
variable {L : ι → LB X}
theorem isLB_lbProd (hL : ∀ i, (L i).IsLB) (n : ι → ℤ) : (lbProd L n).IsLB where
  cover := top_le_iff.1 fun x _ ↦ by
    choose j hj using fun i ↦ Semi.LB.mem_of_cover (hL i) x
    exact Opens.mem_iSup.2 ⟨j, mem_prodChart.2 hj⟩
  g_self j := (res_lbProd_g L n j j _).trans (Finset.prod_eq_one fun i _ ↦ by
    rw [Semi.LB.res_g_self (hL i), one_zpow])
  cocycle j j' j'' := by
    refine (congrArg₂ (· * ·) (res_lbProd_g L n j j' _) (res_lbProd_g L n j' j'' _)).trans
      (Eq.trans ?_ (res_lbProd_g L n j j'' _).symm)
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← mul_zpow, Semi.LB.res_cocycle (hL i)]
theorem isLB_lbInvProd (hL : ∀ i, (L i).IsLB) (S : Finset ι) : (lbInvProd L S).IsLB :=
  isLB_lbProd hL _
theorem cls_lbProd_add (hL : ∀ i, (L i).IsLB) (n m : ι → ℤ) :
    cls _ (isLB_lbProd hL (n + m)) = cls _ (isLB_lbProd hL n) + cls _ (isLB_lbProd hL m) := by
  have h := isLB_tens (isLB_lbProd hL n) (isLB_lbProd hL m)
  refine (cls_eq_iff _ h).2 (iso_of_chart h ⟨fun j ↦ (j, j), fun _ _ h ↦ ⟨h, h⟩, ?_⟩)
  intro y p q hp hq
  refine (gm_lbProd_g L (n + m) (𝟙 X) y p q hp hq).trans (Eq.symm
    ((gm_tens (lbProd L n) (lbProd L m) (𝟙 X) y (p, p) (q, q) ⟨hp, hp⟩ ⟨hq, hq⟩).trans
      ((congrArg₂ (· * ·) (gm_lbProd_g L n (𝟙 X) y p q hp hq)
        (gm_lbProd_g L m (𝟙 X) y p q hp hq)).trans ?_)))
  simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
theorem cls_lbProd_single [DecidableEq ι] (hL : ∀ i, (L i).IsLB) (i : ι) :
    cls _ (isLB_lbProd hL (Pi.single i 1)) = cls (L i) (hL i) := by
  refine (cls_eq_iff _ (hL i)).2 (iso_of_chart (hL i)
    ⟨fun j ↦ j i, fun j ↦ prodChart_le L j i, ?_⟩)
  intro y p q hp hq
  refine (gm_lbProd_g L _ (𝟙 X) y p q hp hq).trans ?_
  rw [Finset.prod_eq_single i (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, zpow_zero]) (by simp),
    Pi.single_eq_same, zpow_one]
theorem cls_lbProd (hL : ∀ i, (L i).IsLB) (n : ι → ℤ) (h : (lbProd L n).IsLB) :
    cls _ h = ∑ i, n i • cls (L i) (hL i) := by
  classical
  let c : (ι → ℤ) →+ Pic X :=
    AddMonoidHom.mk' (fun n ↦ cls _ (isLB_lbProd hL n)) (cls_lbProd_add hL)
  have e : n = ∑ i, n i • (Pi.single i 1 : ι → ℤ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  change c n = _
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, ← e]
  exact congrArg _ (cls_lbProd_single hL i)
theorem cls_lbInvProd (hL : ∀ i, (L i).IsLB) (S : Finset ι) (h : (lbInvProd L S).IsLB) :
    cls _ h = -∑ i ∈ S, cls (L i) (hL i) := by
  classical
  refine (cls_lbProd hL _ h).trans ?_
  simp [Finset.sum_ite_mem]
theorem cls_lbZPow {M : LB X} (hM : M.IsLB) (n : ℤ) (h : (lbZPow M n).IsLB) :
    cls _ h = n • cls M hM := by
  rw [cls_linComb hM, Fintype.sum_unique, pull_id]
theorem nonempty_twist_twist_iso_of_cls_eq (F : X.Modules) {M N P : LB X} (hM : M.IsLB)
    (hN : N.IsLB) (hP : P.IsLB) (h : cls P hP = cls M hM + cls N hN) :
    Nonempty (twist (twist F M) N ≅ twist F P) :=
  Twist.nonempty_twistTwistIso hM hN hP ((cls_eq_iff hN (Semi.LB.isLB_div hP hM)).1
    (by rw [cls_div hP hM, h, add_sub_cancel_left]))
end Prod
section Twists
open CechPic
variable {X Y : Scheme.{0}} (k : Type v) [Field k] [Algebra k Γ(X, ⊤)]
def FiniteCohTwists (F : X.Modules) : Prop := ∀ M : LB X, M.IsLB → FiniteCoh k (twist F M)
def chiPic (F : X.Modules) : Pic X → ℤ :=
  Quotient.lift (fun M ↦ chi k (twist F M.1)) fun M N h ↦
    (Twist.nonempty_iso_of_lbIso M.2 N.2 h).elim (chi_congr k)
variable {F G : X.Modules} {M N : LB X}
variable (F) in

@[simp] theorem chiPic_cls (hM : M.IsLB) : chiPic k F (cls M hM) = chi k (twist F M) := rfl
variable (F) in

@[simp] theorem chiPic_zero : chiPic k F 0 = chi k F := (chi_congr k (Twist.trivIso F)).symm
variable (F) in

theorem chiPic_twist (hM : M.IsLB) (c : Pic X) :
    chiPic k (twist F M) c = chiPic k F (cls M hM + c) := by
  obtain ⟨N, hN, rfl⟩ := cls_surj c
  exact (nonempty_twist_twist_iso_of_cls_eq F hM hN (isLB_tens hM hN) rfl).elim (chi_congr k)
variable (F) in

theorem chi_twistZ (hM : M.IsLB) (n : ℤ) : chi k (twistZ F M n) = chiPic k F (n • cls M hM) := by
  rw [← cls_lbZPow hM n (Twist.isLB_lbZPow hM n), chiPic_cls]
variable {k}
namespace FiniteCohTwists
theorem of_iso (h : FiniteCohTwists k F) (e : F ≅ G) : FiniteCohTwists k G :=
  fun M hM ↦ (h M hM).of_iso ((twistFunctor M).mapIso e)
theorem twist (h : FiniteCohTwists k F) (hM : M.IsLB) : FiniteCohTwists k (twist F M) :=
  fun N hN ↦ (nonempty_twist_twist_iso_of_cls_eq F hM hN (isLB_tens hM hN) rfl).elim
    fun e ↦ (h _ (isLB_tens hM hN)).of_iso e.symm
variable {S : ShortComplex X.Modules}
end FiniteCohTwists
section Push
variable [Algebra k Γ(Y, ⊤)] {f : Y ⟶ X}
  (hf : ∀ r : k, f.appTop (algebraMap k Γ(X, ⊤) r) = algebraMap k Γ(Y, ⊤) r) (H : Y.Modules)
include hf
theorem chi_twist_pushforward_of_isAffineHom [IsAffineHom f] [H.IsQuasicoherent] (hM : M.IsLB) :
    chi k (twist ((Scheme.Modules.pushforward f).obj H) M) = chi k (twist H (M.pull f)) :=
  have := Twist.isQuasicoherent_twist (F := H) (pull_isLB hM f)
  (chi_congr k (Twist.projIso M f H)).symm.trans (chi_pushforward_of_isAffineHom hf _)
theorem chiPic_pushforward_of_isAffineHom [IsAffineHom f] [H.IsQuasicoherent] :
    chiPic k ((Scheme.Modules.pushforward f).obj H) = chiPic k H ∘ pull f := by
  funext c
  obtain ⟨M, hM, rfl⟩ := cls_surj c
  exact chi_twist_pushforward_of_isAffineHom hf H hM
variable {H}
end Push
end Twists
section Inter
open CechPic
variable {X Y Z : Scheme.{0}} (k : Type v) [Field k] [Algebra k Γ(X, ⊤)]
  {ι κ : Type} [Fintype ι] [Fintype κ]
def interNum (F : X.Modules) (L : ι → LB X) : ℤ :=
  ∑ S : Finset ι, (-1 : ℤ) ^ S.card * chi k (twist F (lbInvProd L S))
def interNumOn (f : Z ⟶ X) (L : ι → LB X) : ℤ :=
  interNum k ((Scheme.Modules.pushforward f).obj (structureModule Z)) L
def interNumSub (I : X.IdealSheafData) (L : ι → LB X) : ℤ := interNumOn k I.subschemeι L
def interNumRed (Z : Closeds X) (L : ι → LB X) : ℤ :=
  interNumSub k (Scheme.IdealSheafData.vanishingIdeal Z) L
def topSelfIntersection (M : LB X) (d : ℕ) : ℤ := interNum k (structureModule X) fun _ : Fin d ↦ M
variable {F G : X.Modules} {L L' : ι → LB X} {M N A B : LB X}
variable (F) in

theorem interNum_eq_multiDiff (hL : ∀ i, (L i).IsLB) :
    interNum k F L = multiDiff (fun i ↦ cls (L i) (hL i)) (chiPic k F) 0 :=
  Finset.sum_congr rfl fun S _ ↦ by
    rw [zero_sub, ← cls_lbInvProd hL S (isLB_lbInvProd hL S), chiPic_cls, smul_eq_mul]
variable (F) in

theorem interNum_twist_eq_multiDiff (hL : ∀ i, (L i).IsLB) (hM : M.IsLB) :
    interNum k (twist F M) L = multiDiff (fun i ↦ cls (L i) (hL i)) (chiPic k F) (cls M hM) := by
  rw [interNum_eq_multiDiff k _ hL, funext (chiPic_twist k F hM), multiDiff_translate, add_zero]
variable (F) in

theorem interNum_lbZPow_eq_multiDiff (hM : M.IsLB) (a : ι → ℤ) :
    interNum k F (fun i ↦ lbZPow M (a i)) = multiDiff a (fun n ↦ chi k (twistZ F M n)) 0 := by
  have e := congrFun (multiDiff_comap (zmultiplesHom _ (cls M hM)) a (chiPic k F)) 0
  rw [Function.comp_apply, map_zero] at e
  rw [interNum_eq_multiDiff k F fun i ↦ Twist.isLB_lbZPow hM (a i), funext (chi_twistZ k F hM),
    funext fun i ↦ cls_lbZPow hM (a i) (Twist.isLB_lbZPow hM (a i))]
  exact e.symm
variable (F) in

@[simp] theorem interNum_of_isEmpty [IsEmpty ι] (L : ι → LB X) : interNum k F L = chi k F := by
  rw [interNum_eq_multiDiff k F isEmptyElim, multiDiff_of_isEmpty, chiPic_zero]
section Cons
variable {d : ℕ} {P : Fin d → LB X}
theorem isLB_cons (hM : M.IsLB) (hP : ∀ i, (P i).IsLB) :
    ∀ i, ((Fin.cons M P : Fin (d + 1) → LB X) i).IsLB :=
  Fin.cases hM hP
theorem cls_cons (hM : M.IsLB) (hP : ∀ i, (P i).IsLB) :
    (fun i ↦ cls _ (isLB_cons hM hP i)) =
      (Fin.cons (cls M hM) (fun i ↦ cls (P i) (hP i)) : Fin (d + 1) → Pic X) :=
  funext (Fin.cases rfl fun _ ↦ rfl)
variable (F)
theorem interNum_cons_of_cls_eq_neg (hM : M.IsLB) (hP : ∀ i, (P i).IsLB) (hN : N.IsLB)
    (h : cls N hN = -cls M hM) :
    interNum k F (Fin.cons M P : Fin (d + 1) → LB X) =
      interNum k F P - interNum k (twist F N) P := by
  rw [interNum_eq_multiDiff k F (isLB_cons hM hP), cls_cons hM hP, multiDiff_cons, bwdDiff_apply,
    interNum_twist_eq_multiDiff k F hP hN, interNum_eq_multiDiff k F hP, h, zero_sub]
theorem interNum_cons (hM : M.IsLB) (hP : ∀ i, (P i).IsLB) :
    interNum k F (Fin.cons M P : Fin (d + 1) → LB X) =
      interNum k F P - interNum k (twistZ F M (-1)) P :=
  interNum_cons_of_cls_eq_neg k F hM hP (Twist.isLB_lbZPow hM (-1))
    (by rw [cls_lbZPow hM, neg_one_zsmul])
theorem interNum_one (hM : M.IsLB) :
    interNum k F ![M] = chi k F - chi k (twistZ F M (-1)) :=
  (interNum_cons k F (P := ![]) hM isEmptyElim).trans
    (congrArg₂ (· - ·) (interNum_of_isEmpty k _ _) (interNum_of_isEmpty k _ _))
end Cons
variable {k}
section ShortExact
variable {S : ShortComplex X.Modules}
end ShortExact
section Push
variable [Algebra k Γ(Z, ⊤)] {f : Z ⟶ X}
  (hf : ∀ r : k, f.appTop (algebraMap k Γ(X, ⊤) r) = algebraMap k Γ(Z, ⊤) r)
theorem interNum_eq_of_chiPic_eq {H : Z.Modules} (h : chiPic k F = chiPic k H ∘ pull f)
    (hL : ∀ i, (L i).IsLB) : interNum k F L = interNum k H fun i ↦ (L i).pull f := by
  rw [interNum_eq_multiDiff k F hL, h, multiDiff_comap, Function.comp_apply, map_zero,
    interNum_eq_multiDiff k H fun i ↦ pull_isLB (hL i) f]
  rfl
include hf
theorem interNum_pushforward_of_isAffineHom [IsAffineHom f] (H : Z.Modules) [H.IsQuasicoherent]
    (hL : ∀ i, (L i).IsLB) :
    interNum k ((Scheme.Modules.pushforward f).obj H) L = interNum k H fun i ↦ (L i).pull f :=
  interNum_eq_of_chiPic_eq (chiPic_pushforward_of_isAffineHom hf H) hL
theorem interNumOn_eq_interNum_pull [IsAffineHom f] (hL : ∀ i, (L i).IsLB) :
    interNumOn k f L = interNum k (structureModule Z) fun i ↦ (L i).pull f :=
  interNum_pushforward_of_isAffineHom hf _ hL
end Push
end Inter
section FiniteAlgebra
variable (k : Type v) [Field k] (A : CommRingCat.{0}) [Algebra k A] [Algebra k Γ(Spec A, ⊤)]
  [IsScalarTower k A Γ(Spec A, ⊤)]
theorem chi_structureModule_Spec : chi k (structureModule (Spec A)) = Module.finrank k A := by
  rw [chi_eq_hdim_zero k fun _ hn ↦ coh.subsingleton_of_isAffine _ hn, hdim_def,
    ((coh.zeroUnitSpecEquiv A).restrictScalars k).finrank_eq]
omit [Algebra k Γ(Spec A, ⊤)] [IsScalarTower k A Γ(Spec A, ⊤)] in

abbrev algebraΓSpecOf : Algebra k Γ(Spec A, ⊤) :=
  ((algebraMap A Γ(Spec A, ⊤)).comp (algebraMap k A)).toAlgebra
omit [Algebra k Γ(Spec A, ⊤)] [IsScalarTower k A Γ(Spec A, ⊤)] in

theorem isScalarTower_algebraΓSpecOf :
    letI := algebraΓSpecOf k A
    IsScalarTower k A Γ(Spec A, ⊤) :=
  letI := algebraΓSpecOf k A
  .of_algebraMap_eq fun _ ↦ rfl
end FiniteAlgebra
section Examples
example : letI := algebraΓSpecOf ℝ (.of (Polynomial ℝ))
    interNumOn ℝ (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℝ) Complex.I).toRingHom))
      (![] : Fin 0 → LB (Spec (.of (Polynomial ℝ)))) = 2 := by
  letI := algebraΓSpecOf ℝ (.of (Polynomial ℝ))
  letI := algebraΓSpecOf ℝ (.of ℂ)
  have := isScalarTower_algebraΓSpecOf ℝ (.of ℂ)
  rw [interNumOn_eq_interNum_pull ?_ isEmptyElim, interNum_of_isEmpty, chi_structureModule_Spec]
  · exact congrArg _ Complex.finrank_real_complex
  · intro r
    have := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (Polynomial.aeval (R := ℝ) Complex.I).toRingHom)) (algebraMap ℝ _ r)
    refine this.symm.trans ?_
    exact congrArg (Scheme.ΓSpecIso (.of ℂ)).inv ((Polynomial.aeval Complex.I).commutes r)
example {X : Scheme.{0}} (k : Type) [Field k] [Algebra k Γ(X, ⊤)] (F : X.Modules) {M : LB X}
    (hM : M.IsLB) (a b : ℤ) (h : ∀ n : ℤ, chi k (twistZ F M n) = a * n + b) :
    interNum k F ![M] = a ∧ interNum k F (fun _ : Fin 1 ↦ lbZPow M (-1)) = -a := by
  constructor
  · rw [interNum_one k F hM, chi_congr k (Twist.twistZZeroIso F hM), h, h]; ring
  · rw [interNum_lbZPow_eq_multiDiff k F hM, multiDiff_const]
    simp [bwdDiff_apply, h]
end Examples
end GlobalTheory


