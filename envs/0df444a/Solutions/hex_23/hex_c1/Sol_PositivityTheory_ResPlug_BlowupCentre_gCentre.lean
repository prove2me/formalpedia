-- Prove2me | solution 1 for PositivityTheory.ResPlug.BlowupCentre.gCentre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:16:40.461519+00:00
-- url     : https://prove2.me/submissions/1b25353d-0ae2-4479-bfee-e7fb22b2739e

import Mathlib
import Definitions.hex_1d.hex_3b.Def_Development_ResolutionOfSingularities_Statements
import Definitions.hex_fe.hex_90.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsClopen
import Definitions.hex_85.hex_ae.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsChartNormalization
import Definitions.hex_05.hex_79.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NotSubsetOfDenseCompl_8b1e5979a66a1baf
import Definitions.hex_09.hex_a3.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_ExistsFinsetComapProdIdealEqSpanProdCoord
import Theorems.hex_51.hex_47.Thm_PositivityTheory_ResPlug_BlowupCentre_mem_support_iff_forall_notMem_basicOpen
import Theorems.hex_d6.hex_20.Thm_PositivityTheory_ResPlug_BlowupCentre_mem_basicOpen_iff_notMem_primeIdealOf
import Theorems.hex_fe.hex_1e.Thm_PositivityTheory_ResPlug_BlowupCentre_etaleChartCoord_eq_coord
import Theorems.hex_a9.hex_31.Thm_PositivityTheory_ResPlug_BlowupCentre_exists_finset_comap_prod_ideal_eq_span_prod_coord
import Theorems.hex_f9.hex_75.Thm_PositivityTheory_ResPlug_BlowupCentre_support_prod_eq_iUnion
import Theorems.hex_85.hex_33.Thm_PositivityTheory_ResPlug_BlowupCentre_exists_chart_normal
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_51.hex_78.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_algebra_etale
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_7d.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ideal_eq_span_coord
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_da.hex_a9.Thm_FunctorialResolution_EmbeddedResolution_etaleChartCoord_injective
import Theorems.hex_4c.hex_dd.Thm_FunctorialResolution_EmbeddedResolution_exists_isRegularParameterSystem_with_coords_of_mem_prime
import Theorems.hex_7e.hex_e5.Thm_FunctorialResolution_EmbeddedResolution_isRadical_span_singleton_prod_etaleChartCoord
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_d8.hex_d4.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_restrict_coordIdeal_of_le
import Theorems.hex_1e.hex_ff.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_top_of_le
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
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
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_c6.hex_e7.Thm_P2M_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_comap___a4ce28546e44
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Derivation.liftToLocalization_algebraMap
attribute [local simp] Derivation.mapToLocalization_algebraMap
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheaf_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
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
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60



set_option autoImplicit false
universe u
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open PositivityTheory PositivityTheory.ResPlug PositivityTheory.ResPlug.BlowupCentre
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace PositivityTheory.ResPlug.BlowupCentre
theorem _root_.solution : GCentre := by
  intro k _ X q _ Z L F _ hZ hF x hx
  classical
  obtain ⟨U, hxU, m, c0, hc0, he0, a, S, h1, h2, h3, h4⟩ := hZ x hx
  let c : EtaleChart q U m := ⟨c0, hc0, he0⟩
  obtain ⟨V, hVaff, hxV, hVU⟩ : ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ V ≤ U := by
    obtain ⟨V, hVmem, hxV, hVU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens X) hxU
    exact ⟨V, hVmem, hxV, hVU⟩
  have h2' : ∀ i, ∀ hi : i < L.length, a i = none → restrictIdeal (L[i]'hi) U = ⊤ := by
    intro i hi hg
    rw [restrictIdeal_eq_comap_ι]
    exact h2 i hi hg
  have h3' : ∀ i, ∀ hi : i < L.length, ∀ t, a i = some t → restrictIdeal (L[i]'hi) U = c.coordIdeal {t} := by
    intro i hi t hg
    rw [restrictIdeal_eq_comap_ι]
    exact h3 i hi t hg
  have h4' : restrictIdeal Z U = c.coordIdeal S := by
    rw [restrictIdeal_eq_comap_ι]
    exact h4
  have hdesc : ∀ i, ∀ hi : i < L.length, (a i = none → restrictIdeal (L[i]'hi) V = ⊤) ∧
      ∀ j, a i = some j → restrictIdeal (L[i]'hi) V = (c.restrict hVU).coordIdeal {j} :=
    fun i hi => ⟨fun hg => restrictIdeal_eq_top_of_le _ hVU (h2' i hi hg),
      fun j hg => restrictIdeal_eq_restrict_coordIdeal_of_le hVU c _ {j} (h3' i hi j hg)⟩
  have hinj : ∀ i i', i < L.length → i' < L.length → ∀ j, a i = some j → a i' = some j → i = i' :=
    fun i i' hi hi' j h h' => h1 i hi i' hi' j h h'
  obtain ⟨V', hV', hxV', c', γ, hγ, hinjγ, hmem, hZV'⟩ :=
    exists_chart_normal L x V hVaff hxV (c.restrict hVU) a hdesc hinj Z S
      (restrictIdeal_eq_restrict_coordIdeal_of_le hVU c Z S h4')
  have hZid : Z.ideal ⟨V', hV'⟩ = Ideal.span (c'.coord '' (S : Set (Fin m))) :=
    c'.ideal_eq_span_coord hV' Z S hZV'
  have hSmem : ∀ j ∈ S, c'.coord j ∈ (hV'.primeIdealOf ⟨x, hxV'⟩).asIdeal := by
    intro j hj
    have hin : c'.coord j ∈ Z.ideal ⟨V', hV'⟩ := by
      rw [hZid]; exact Ideal.subset_span ⟨j, hj, rfl⟩
    have h0 := (mem_support_iff_forall_notMem_basicOpen Z hV' hxV').mp hx _ hin
    by_contra hc
    exact h0 ((mem_basicOpen_iff_notMem_primeIdealOf hV' _ ⟨x, hxV'⟩).mpr hc)
  obtain ⟨J₀, hJ₀mem, hJ₀⟩ :=
    exists_finset_comap_prod_ideal_eq_span_prod_coord (𝟙 X) ⟨V', hV'⟩ hV' (fun y hy => hy) c' L γ
      (fun i h hg => by rw [Scheme.IdealSheafData.comap_id]; exact (hγ i h).1 hg)
      (fun i h j hg => by rw [Scheme.IdealSheafData.comap_id]; exact (hγ i h).2 j hg) hinjγ
  rw [Scheme.IdealSheafData.comap_id] at hJ₀
  have hJS : ∀ j ∈ J₀ ∪ S, c'.coord j ∈ (hV'.primeIdealOf ⟨x, hxV'⟩).asIdeal := by
    intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · obtain ⟨i, hi, hγi⟩ := hJ₀mem j hj
      exact hmem i hi j hγi
    · exact hSmem j hj
  obtain ⟨N, f, hfcoord, hfreg⟩ :=
    exists_isRegularParameterSystem_with_coords_of_mem_prime hV' c' x hxV' (J₀ ∪ S) hJS
  choose ι hι using hfcoord
  have hntr : Nontrivial Γ(X, V') := by
    rcases subsingleton_or_nontrivial Γ(X, V') with hs | hs
    · exfalso
      refine (hV'.primeIdealOf ⟨x, hxV'⟩).isPrime.ne_top ?_
      rw [Ideal.eq_top_iff_one]
      have h10 : (1 : Γ(X, V')) = 0 := @Subsingleton.elim _ hs 1 0
      rw [h10]
      exact Submodule.zero_mem _
    · exact hs
  have hcinj : Function.Injective c'.coord := by
    have h := @etaleChartCoord_injective k _ m Γ(X, V') _ c'.algebra (c'.algebra_etale hV') hntr
    intro a b hab
    refine h ?_
    simp only [etaleChartCoord_eq_coord]
    exact hab
  have hrad := @isRadical_span_singleton_prod_etaleChartCoord k _ m Γ(X, V') _ c'.algebra
    (c'.algebra_etale hV') J₀
  simp only [etaleChartCoord_eq_coord] at hrad
  let ιJ : { x // x ∈ J₀ } → Fin N := fun j => ι j.1 (Finset.mem_union_left S j.2)
  let ιS : { x // x ∈ S } → Fin N := fun j => ι j.1 (Finset.mem_union_right J₀ j.2)
  have hinj2 : ∀ a ∈ J₀.attach, ∀ b ∈ J₀.attach, ιJ a = ιJ b → a = b := by
    intro a _ b _ hab
    have h1 : c'.coord a.1 = c'.coord b.1 := by
      rw [← hι a.1 (Finset.mem_union_left S a.2), ← hι b.1 (Finset.mem_union_left S b.2)]
      exact congrArg f hab
    exact Subtype.ext (hcinj h1)
  have hprodJ : (∏ i ∈ J₀.attach.image ιJ, f i) = ∏ j ∈ J₀, c'.coord j := by
    rw [Finset.prod_image hinj2, ← Finset.prod_attach J₀ (fun j => c'.coord j)]
    exact Finset.prod_congr rfl fun j _ => hι j.1 _
  have himS : f '' ((S.attach.image ιS : Finset (Fin N)) : Set (Fin N)) = c'.coord '' (S : Set (Fin m)) := by
    ext y
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j.1, j.2, (hι j.1 _).symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨_, ⟨⟨j, hj⟩, rfl⟩, hι j _⟩
  have hFeq : F = L.prod.support := by
    ext y
    rw [← hF, support_prod_eq_iUnion]
  refine ⟨⟨V', hV'⟩, hxV', N, f, J₀.attach.image ιJ, S.attach.image ιS, hfreg, ?_, ?_⟩
  · rw [hFeq, Scheme.IdealSheafData.vanishingIdeal_support, Scheme.IdealSheafData.radical_ideal, hJ₀,
      hrad.radical, hprodJ]
  · rw [hZid, himS]
end PositivityTheory.ResPlug.BlowupCentre
