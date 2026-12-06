-- Prove2me | solution 1 for GlobalTheory.FieldPair.UnramOrd.ord_eq_of_etTower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:47:15.963647+00:00
-- url     : https://prove2.me/submissions/a5981f02-4dd0-4226-93a1-29e2e4912ad3

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_90.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothOfRelativeDimensionDescendsEtaleCover
import Definitions.hex_7c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapComapMaximalIdealEqOfFormallyUnramifiedStatement
import Definitions.hex_82.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceOrdEqAlongEtaleTower
import Theorems.hex_60.hex_be.Thm_GlobalTheory_FieldPair_UnramOrd_isUnit_iff
import Theorems.hex_d8.hex_b6.Thm_GlobalTheory_FieldPair_UnramOrd_isLocalization
import Theorems.hex_ec.hex_09.Thm_GlobalTheory_FieldPair_UnramOrd_mem_comap_iff
import Theorems.hex_c1.hex_15.Thm_GlobalTheory_FieldPair_UnramOrd_le_of_isPrimeOf
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_00.hex_6b.Thm_GlobalTheory_Discrepancy_DivOver_ord_inv
import Theorems.hex_f8.hex_cc.Thm_GlobalTheory_Discrepancy_DivOver_ord_pow
import Theorems.hex_03.hex_74.Thm_GlobalTheory_FieldPair_Place_IsFormOrd_ne_zero
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_FieldPair_Place_ext
import Theorems.hex_e1.hex_be.Thm_GlobalTheory_FieldPair_Place_ordQ_single
import Theorems.hex_fd.hex_98.Thm_GlobalTheory_FieldPair_Place_ord_inv
import Theorems.hex_88.hex_6f.Thm_GlobalTheory_FieldPair_Place_ord_irreducible
import Theorems.hex_e6.hex_f2.Thm_GlobalTheory_FieldPair_Place_ord_mul
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_FieldPair_Place_ord_nonneg_iff
import Theorems.hex_7c.hex_ad.Thm_GlobalTheory_FieldPair_Place_ord_one
import Theorems.hex_a3.hex_65.Thm_GlobalTheory_FieldPair_Place_ord_pow
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d9.hex_02.Thm_GlobalTheory_Points_PtsOver_map_map
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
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
import Theorems.hex_2d.hex_a8.Thm_GlobalTheory_SmoothDescent_flat_of_formallySmooth_of_essFiniteType
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_a3.hex_c0.Thm_P2M_GlobalTheory_T_map_comap_maximalIdeal_eq_of_formallyUnramified__d8da22279d5f
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FieldPair.Place.ordQ_single
attribute [local simp] GlobalTheory.FieldPair.Place.ord_one
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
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
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.UnramOrd
namespace GlobalTheory.FieldPair.UnramOrd
theorem _root_.solution : ∀ {K L : Type} [Field K] [Field L] (cK : ℂ →+* K) (cL : ℂ →+* L) (r : ℕ)
    (R : Subring K) (T : Subring L)
    (ι : R →+* T) (ψ : T →+* R) (τ : Fin r → T) (P : Place cL) (P0 : Place cK),
  IsEtTower cK R cL T ι ψ τ → P.IsPrimeOf T → P0.IsPrimeOf R →
  (∀ g : R, g ≠ 0 → (P0.ord (g : K) = 0 ↔ P.ord (ι g : L) = 0)) →
  ∀ g : R, g ≠ 0 → P.ord (ι g : L) = P0.ord (g : K) := by
  intro K L _ _ cK cL r R T ι ψ τ P P0 hE hP hP0 hz
  have hinj : Function.Injective ι := fun a b e => by
    have := congrArg ψ e
    rwa [hE.retr, hE.retr] at this
  have hιK : ∀ g : R, (g : K) ≠ 0 → ((ι g : T) : L) ≠ 0 := fun g hg e => hg (by
    have : ι g = ι 0 := by rw [map_zero]; exact Subtype.ext e
    rw [hinj this]; rfl)
  have hz' : ∀ g : R, (g : K) ≠ 0 → (P0.ord (g : K) = 0 ↔ P.ord (ι g : L) = 0) :=
    fun g hg => hz g fun e => hg (by rw [e]; rfl)
  letI : Algebra ℂ R := (cK.codRestrict R hE.base.const_mem).toAlgebra
  haveI : Algebra.EssFiniteType ℂ R := hE.base.essFiniteType
  haveI : IsNoetherianRing R := Algebra.EssFiniteType.isNoetherianRing ℂ R
  let A := MvPolynomial (Fin r) R
  let φ : A →+* T := MvPolynomial.eval₂Hom ι τ
  have hφC : ∀ g : R, φ (MvPolynomial.C g) = ι g := fun g => MvPolynomial.eval₂Hom_C ι τ g
  letI : Algebra A T := φ.toAlgebra
  haveI : Algebra.FormallyEtale A T := hE.etale
  haveI : Algebra.EssFiniteType A T := by
    have h1 : (φ.comp (MvPolynomial.C.comp (cK.codRestrict R hE.base.const_mem))).EssFiniteType := by
      have e : φ.comp (MvPolynomial.C.comp (cK.codRestrict R hE.base.const_mem)) =
          cL.codRestrict T hE.top.const_mem := by
        ext a
        simp only [RingHom.coe_comp, Function.comp_apply, hφC]
        exact hE.const a
      rw [e]; exact hE.top.essFiniteType
    exact RingHom.EssFiniteType.of_comp _ h1
  haveI : Module.Flat A T := GlobalTheory.SmoothDescent.flat_of_formallySmooth_of_essFiniteType A T
  let j : T →+* P.ring := incl P hP.1
  letI : Algebra T P.ring := j.toAlgebra
  letI : Algebra A P.ring := (j.comp φ).toAlgebra
  haveI : IsScalarTower A T P.ring := IsScalarTower.of_algebraMap_eq' rfl
  haveI := isLocalization P hP
  haveI : Algebra.FormallyUnramified T P.ring :=
    Algebra.FormallyUnramified.of_isLocalization ((IsUnit.submonoid P.ring).comap j)
  haveI : Algebra.FormallyUnramified A P.ring := Algebra.FormallyUnramified.comp A T P.ring
  haveI : Algebra.EssFiniteType T P.ring :=
    Algebra.EssFiniteType.of_isLocalization P.ring ((IsUnit.submonoid P.ring).comap j)
  haveI : Algebra.EssFiniteType A P.ring := Algebra.EssFiniteType.comp A T P.ring
  have hmax := GlobalTheory.T.map_comap_maximalIdeal_eq_of_formallyUnramified' A P.ring
  let q : Ideal T := (IsLocalRing.maximalIdeal P.ring).comap j
  let p : Ideal R := (IsLocalRing.maximalIdeal P0.ring).comap (incl P0 hP0.1)
  haveI : q.IsPrime := Ideal.comap_isPrime _ _
  haveI : p.IsPrime := Ideal.comap_isPrime _ _
  have hpq : ∀ g : R, g ∈ p ↔ ι g ∈ q := by
    intro g
    rw [mem_comap_iff P0 hP0.1, mem_comap_iff P hP.1]
    by_cases hg : (g : K) = 0
    · have : g = 0 := Subtype.ext hg
      subst this; simp
    · simp only [hg, hιK g hg, false_or]
      exact not_congr (hz' g hg)

  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible P0.ring
  obtain ⟨π, hπR, b, hbR, hb0, hbo, eπ⟩ := hP0.2 t t.2
  have ht0 : (t : K) ≠ 0 := fun e => ht.ne_zero (Subtype.ext e)
  have hπ0 : π ≠ 0 := by rw [← eπ]; exact mul_ne_zero ht0 hb0
  have hπo : P0.ord π = 1 := by
    rw [← eπ, P0.ord_mul ht0 hb0, hbo, P0.ord_irreducible ht, add_zero]
  let π' : R := ⟨π, hπR⟩
  have hdiv : ∀ g : R, (g : K) ≠ 0 → ∀ k : ℕ, (k : ℤ) ≤ P0.ord g →
      ∃ a b : R, (b : K) ≠ 0 ∧ P0.ord b = 0 ∧ g * b = a * π' ^ k := by
    intro g hg k hk
    have hπk : (π : K) ^ k ≠ 0 := pow_ne_zero _ hπ0
    have hf0 : (g : K) / π ^ k ≠ 0 := div_ne_zero hg hπk
    have hf : (g : K) / π ^ k ∈ P0.ring := by
      rw [← P0.ord_nonneg_iff hf0, div_eq_mul_inv, P0.ord_mul hg (inv_ne_zero hπk), P0.ord_inv,
        P0.ord_pow, hπo]
      linarith
    obtain ⟨a, ha, b, hb, hb0, hbo, e⟩ := hP0.2 _ hf
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, hb0, hbo, Subtype.ext ?_⟩
    show (g : K) * b = a * π ^ k
    rw [← e]
    field_simp
  have hπp : π' ∈ p := (mem_comap_iff P0 hP0.1 π').2 (Or.inr (by rw [show ((π' : R) : K) = π from rfl, hπo]; simp))

  have hq' : q.comap (algebraMap A T) = Ideal.map (MvPolynomial.C : R →+* A) p := by
    have hle : Ideal.map (MvPolynomial.C : R →+* A) p ≤ q.comap (algebraMap A T) := by
      rw [Ideal.map_le_iff_le_comap]
      intro g hg
      rw [Ideal.mem_comap, Ideal.mem_comap]
      change φ (MvPolynomial.C g) ∈ q
      rw [hφC]
      exact (hpq g).1 hg
    haveI : (q.comap (algebraMap A T)).IsPrime := Ideal.comap_isPrime _ _
    haveI : q.LiesOver (q.comap (algebraMap A T)) := ⟨rfl⟩
    haveI : (Ideal.map (MvPolynomial.C : R →+* A) p).IsPrime := by
      rw [← Ideal.mk_ker (I := p), ← MvPolynomial.ker_map]
      exact RingHom.ker_isPrime _
    obtain ⟨Q, hQq, hQp, hQl⟩ := Ideal.exists_ideal_le_liesOver_of_le
      (p := Ideal.map (MvPolynomial.C : R →+* A) p) (q := q.comap (algebraMap A T)) q hle
    have hQ0 : Q ≠ ⊥ := by
      intro hQ
      have hm : MvPolynomial.C π' ∈ Q.comap (algebraMap A T) := by
        rw [← Ideal.under_def, ← hQl.over]
        exact Ideal.mem_map_of_mem _ hπp
      rw [hQ, Ideal.mem_comap, Ideal.mem_bot] at hm
      change φ (MvPolynomial.C π') = 0 at hm
      rw [hφC] at hm
      exact hιK π' hπ0 (by rw [hm]; rfl)
    have hQe := le_antisymm hQq (le_of_isPrimeOf P hP Q hQ0 hQq)
    rw [← hQe, ← Ideal.under_def]
    exact hQl.over.symm

  have hspan : IsLocalRing.maximalIdeal P.ring ≤ Ideal.span {j (ι π')} := by
    have e1 : (IsLocalRing.maximalIdeal P.ring).comap (algebraMap A P.ring) =
        q.comap (algebraMap A T) := by
      rw [IsScalarTower.algebraMap_eq A T P.ring, ← Ideal.comap_comap]
      rfl
    rw [← hmax, e1, hq', Ideal.map_map, Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap]
    change j (φ (MvPolynomial.C g)) ∈ _
    rw [hφC]
    by_cases hg0 : (g : K) = 0
    · rw [show g = 0 from Subtype.ext hg0, map_zero, map_zero]
      exact Ideal.zero_mem _
    have hk : ((1 : ℕ) : ℤ) ≤ P0.ord g := by
      have h1 := ((mem_comap_iff P0 hP0.1 g).1 hg).resolve_left hg0
      have h2 := (P0.ord_nonneg_iff hg0).2 (hP0.1 _ g.2)
      push_cast
      omega
    obtain ⟨a, b, hb0, hbo, e⟩ := hdiv g hg0 1 hk
    have hu : IsUnit (j (ι b)) := (isUnit_iff P _).2 ⟨hιK b hb0, (hz' b hb0).1 hbo⟩
    have e' : j (ι g) * j (ι b) = j (ι a) * j (ι π') := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, e, pow_one]
    rw [Ideal.mem_span_singleton']
    refine ⟨j (ι a) * ↑hu.unit⁻¹, ?_⟩
    rw [mul_right_comm, ← e', mul_assoc, IsUnit.mul_val_inv, mul_one]
  have hπ1 : P.ord ((ι π' : T) : L) = 1 := by
    obtain ⟨s, hs⟩ := IsDiscreteValuationRing.exists_irreducible P.ring
    have hsm : s ∈ IsLocalRing.maximalIdeal P.ring :=
      (IsLocalRing.mem_maximalIdeal _).2 hs.not_isUnit
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hspan hsm)
    have hs0 : (s : L) ≠ 0 := fun e => hs.ne_zero (Subtype.ext e)
    have hc' : (c : L) * ((ι π' : T) : L) = s := congrArg Subtype.val hc
    have hc0 : (c : L) ≠ 0 := fun e => hs0 (by rw [← hc', e, zero_mul])
    have hπ0' := hιK π' hπ0
    have h1 := P.ord_irreducible hs
    rw [← hc', P.ord_mul hc0 hπ0'] at h1
    have h2 := (P.ord_nonneg_iff hc0).2 c.2
    have h3 : P.ord ((ι π' : T) : L) ≠ 0 :=
      ((mem_comap_iff P hP.1 (ι π')).1 ((hpq π').1 hπp)).resolve_left hπ0'
    have h4 := (P.ord_nonneg_iff hπ0').2 (hP.1 _ (ι π').2)
    omega
  intro g hg
  have hg0 : (g : K) ≠ 0 := fun e => hg (Subtype.ext e)
  have hgn := (P0.ord_nonneg_iff hg0).2 (hP0.1 _ g.2)
  obtain ⟨a, b, hb0, hbo, e⟩ := hdiv g hg0 (P0.ord g).toNat (by rw [Int.toNat_of_nonneg hgn])
  have eK : (g : K) * b = a * π ^ (P0.ord g).toNat := congrArg Subtype.val e
  have ha0 : (a : K) ≠ 0 := by
    intro ha
    rw [ha, zero_mul] at eK
    exact mul_ne_zero hg0 hb0 eK
  have hao : P0.ord a = 0 := by
    have := congrArg P0.ord eK
    rw [P0.ord_mul hg0 hb0, P0.ord_mul ha0 (pow_ne_zero _ hπ0), P0.ord_pow, hπo, hbo,
      Int.toNat_of_nonneg hgn] at this
    linarith
  have eL : ((ι g : T) : L) * ((ι b : T) : L) = ((ι a : T) : L) * ((ι π' : T) : L) ^ (P0.ord g).toNat := by
    have := congrArg (fun x : R => ((ι x : T) : L)) e
    simpa using this
  have := congrArg P.ord eL
  rw [P.ord_mul (hιK g hg0) (hιK b hb0), P.ord_mul (hιK a ha0) (pow_ne_zero _ (hιK π' hπ0)),
    P.ord_pow, hπ1, (hz' b hb0).1 hbo, (hz' a ha0).1 hao, Int.toNat_of_nonneg hgn] at this
  linarith
end GlobalTheory.FieldPair.UnramOrd
