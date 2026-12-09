-- Prove2me | solution 1 for GlobalTheory.KeyFam.polFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:41:09.618832+00:00
-- url     : https://prove2.me/submissions/9ab11f3f-3f31-414d-a692-67fae2e39ebd

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_c6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAbelianSchemeThick
import Definitions.hex_23.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAlgHomOfFiniteTypeOfIsAlgClosed
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsAffineOpenLeOfIsQProjOver
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SqOfCalculus
import Definitions.hex_3f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPointOfPerLev
import Definitions.hex_73.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPerLev
import Definitions.hex_52.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsTwoTorsionTranslateSameLambdaBundleStatement
import Definitions.hex_19.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PotentiallyKnownOfSameLambdaBundleStatement
import Definitions.hex_bf.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LiftIdempotentEqOfSameComplexComponentStatement
import Definitions.hex_4b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_GeomIntegralOfEtaleFaithfullyFlatCoverStatement
import Definitions.hex_08.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelFamilyStandardLevelPointsSameComponentStatement
import Definitions.hex_d3.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSiegelFamilyOverNumberFieldStatement
import Definitions.hex_2e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNumberFieldPointSiegelFamilyKnownValueStatement
import Definitions.hex_ef.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSymmetricSqrtPrincipalSiegelFiniteEtaleStatement
import Definitions.hex_9b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRigidTranslatePrincipalPolarisationOrderTwStatement
import Definitions.hex_71.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PolarizedFamilyOfThetaUniformization
import Theorems.hex_8a.hex_e7.Thm_GlobalTheory_KeyFam_PolFamPf_exists_polPB
import Theorems.hex_1b.hex_88.Thm_GlobalTheory_KeyFam_PolFamPf_polPB_cancel
import Theorems.hex_f4.hex_e6.Thm_GlobalTheory_KeyFam_PolFamPf_exists_translate
import Theorems.hex_38.hex_8e.Thm_GlobalTheory_KeyFam_PolFamPf_exists_lift_point
import Theorems.hex_2c.hex_12.Thm_GlobalTheory_KeyFam_PolFamPf_exists_affine
import Theorems.hex_a6.hex_37.Thm_GlobalTheory_KeyFam_PolFamPf_spMap_inj
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_a2.hex_d2.Thm_GlobalTheory_KeyFam_SameLam_exists_polPB
import Theorems.hex_2f.hex_82.Thm_GlobalTheory_KeyFam_exists_perLev
import Theorems.hex_d1.hex_82.Thm_GlobalTheory_KeyFam_exists_point_of_perLev
import Theorems.hex_4d.hex_2d.Thm_GlobalTheory_KeyFam_sqOf_calculus
import Theorems.hex_29.hex_77.Thm_GlobalTheory_KeyPow_keyIn_baseChange
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_61.hex_1a.Thm_GlobalTheory_LevelTheta_spMap_comp
import Theorems.hex_87.hex_a2.Thm_GlobalTheory_LinDescent_exists_translate
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_e6.hex_df.Thm_GlobalTheory_PolTranslate_exists_translate
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_b8.hex_3e.Thm_GlobalTheory_PushInv_exists_affine
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_db.hex_65.Thm_GlobalTheory_Retract_exists_affine
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_3a.hex_3b.Thm_GlobalTheory_SiegelNearby_exists_polPB
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c4.hex_64.Thm_GlobalTheory_T_exists_numberField_point_siegelFamily_knownValue
import Theorems.hex_7a.hex_0c.Thm_GlobalTheory_T_exists_siegelFamily_over_numberField
import Theorems.hex_7c.hex_93.Thm_GlobalTheory_T_exists_symmetric_sqrt_principal_siegel_finite_etale
import Theorems.hex_f0.hex_41.Thm_GlobalTheory_T_geom_integral_of_etale_faithfully_flat_cover
import Theorems.hex_5d.hex_38.Thm_GlobalTheory_T_lift_idempotent_eq_of_sameComplexComponent
import Theorems.hex_65.hex_94.Thm_GlobalTheory_T_potentiallyKnown_of_same_lambdaBundle
import Theorems.hex_c2.hex_76.Thm_GlobalTheory_T_siegelFamily_standard_level_points_same_component
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_22.hex_b3.Thm_GlobalTheory_ThetaAffineGlue_exists_affine
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_57.hex_c1.Thm_GlobalTheory_ZM_CoordChart_spMap_comp
import Theorems.hex_23.hex_2f.Thm_GlobalTheory_ZM_CoordChart_spMap_inj
import Theorems.hex_01.hex_f2.Thm_GlobalTheory_ZM_DenseFib_spMap_inj
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_1c.hex_fc.Thm_GlobalTheory_ZM_NearBuild_spMap_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_7f.hex_e8.Thm_GlobalTheory_ZM_UnivProp_spMap_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_12.hex_b9.Thm_GlobalTheory_keyPB_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory.KeyFam.PolFamPf
namespace GlobalTheory.KeyFam
theorem _root_.solution : Out.Laws → Out.Laws2 → ThetaUnifAV → GlobalTheory.TorusAlgebraic → PolFam := by
  intro hL hL2 hU hA P hg
  obtain ⟨k, K, _, _, ζ, σ, hk, ho, hζ, ⟨F⟩⟩ := GlobalTheory.T.exists_siegelFamily_over_numberField hL hL2 hU P.g hg
  obtain ⟨τ, lev, hper⟩ := exists_perLev hU P P.g k rfl
  obtain ⟨p, χ, hp, hP, hlev⟩ := exists_point_of_perLev hL P.g k K ζ σ F hg hk ho hζ P τ lev hper
  obtain ⟨K₁, _, _, j₁, σ₁, y, q, χy, τ', hσ, hq, hy, hyq, hpt⟩ :=
    GlobalTheory.T.exists_numberField_point_siegelFamily_knownValue hL hU P.g k K ζ σ F hg hk ho hζ inferInstance
  have hq' : (spMap σ₁ ≫ q) ≫ F.s = spMap σ := by rw [Category.assoc, hq, ← spMap_comp, hσ]
  have hc := GlobalTheory.T.siegelFamily_standard_level_points_same_component hL hL2 hU hA P.g k K ζ σ F hg hk ho hζ τ τ' p _ hp hq' ⟨P, lev, χ, hper, hP, hlev⟩ hpt
  obtain ⟨R, _, i, a, p', q', hi, ha, rfl, rfl⟩ := exists_affine F.s F.qproj p q
  letI := σ.toAlgebra
  letI := j₁.toAlgebra
  letI := a.toAlgebra
  have hp' : p'.comp a = σ := spMap_inj (by rw [spMap_comp, ← ha, ← hp, Category.assoc])
  have hq'' : q'.comp a = j₁ := spMap_inj (by rw [spMap_comp, ← ha, ← hq, Category.assoc])
  let pA : R →ₐ[K] ℂ := { p' with commutes' := fun r => DFunLike.congr_fun hp' r }
  let qA : R →ₐ[K] K₁ := { q' with commutes' := fun r => DFunLike.congr_fun hq'' r }
  let σA : K₁ →ₐ[K] ℂ := { σ₁ with commutes' := fun r => DFunLike.congr_fun hσ r }
  have hsm : Smooth F.s := by
    have := F.smooth
    exact SmoothOfRelativeDimension.smooth (P.g * (P.g + 1) / 2) F.s
  have hid := GlobalTheory.T.lift_idempotent_eq_of_sameComplexComponent K F.X F.s R i pA (σA.comp qA) hsm hi ha (by
    have e : spMap (σA.comp qA).toRingHom ≫ i = spMap σ₁ ≫ spMap q' ≫ i := by
      rw [← Category.assoc, ← spMap_comp]; rfl
    rw [e]; exact hc)
  haveI : Algebra.Smooth K R := by
    have : Smooth (spMap a) := ha ▸ inferInstance
    exact RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 this)
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  letI : Algebra ℚ R := (a.comp (algebraMap ℚ K)).toAlgebra
  have hu : IsUnit ζ := by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    rw [h0, map_zero] at hζ
    exact Complex.exp_ne_zero _ hζ.symm
  obtain ⟨R₁, _, _, Q, φ, ⟨c₁, c₂, c₃⟩, hQ, hT⟩ := GlobalTheory.T.exists_symmetric_sqrt_principal_siegel_finite_etale hL P.g k K ζ R F.X F.s F.univ i (by omega) hu F.princ
  obtain ⟨p₁, hp₁⟩ := exists_lift_point (R₁ := R₁) p'
  obtain ⟨Q', φ', ψ, hQ', hψ⟩ := exists_translate hL F.univ _ Q φ hQ hT (spMap p₁) P χ (by
    rw [← Category.assoc, ← spMap_comp, hp₁]; exact hP)
  letI : Algebra K R₁ := ((algebraMap R R₁).comp a).toAlgebra
  haveI : IsScalarTower K R R₁ := IsScalarTower.of_algebraMap_eq' rfl
  let p₁A : R₁ →ₐ[K] ℂ :=
    { p₁ with commutes' := fun r => (DFunLike.congr_fun hp₁ (a r)).trans (DFunLike.congr_fun hp' r) }
  have hpp : p₁A.comp (IsScalarTower.toAlgHom K R R₁) = pA := AlgHom.ext fun r => DFunLike.congr_fun hp₁ r
  obtain ⟨k', _, _, S, _, _, j, s, s₀, ii, hS, hs, hs₀⟩ :=
    GlobalTheory.T.geom_integral_of_etale_faithfully_flat_cover K R R₁ K₁ σA p₁A qA ⟨c₁, c₂, c₃⟩ (by rw [hpp]; exact hid)
  obtain ⟨Q'', π, hπ⟩ := exists_polPB hL.polBaseChange (spMap j) Q'
  obtain ⟨ψ', hψ'⟩ := polPB_cancel (g := spMap s) hπ (by
    rw [← spMap_comp, hs]; exact hψ)
  refine ⟨k', inferInstance, inferInstance, S, inferInstance, inferInstance, Q'', s, s₀, ψ', hS, hψ',
    fun P₀ φ₀ h₀ => ?_⟩
  have a₁ := (sqOf_calculus _ k K ζ F.X _ _ F.s F.univ _).1 _ _ _ _ _
    ((sqOf_calculus _ k K ζ F.X _ _ F.s F.univ _).1 _ _ _ _ _ hQ' hπ) h₀
  obtain ⟨y', hy'⟩ := keyIn_baseChange hL.polBaseChange K₁ k' y ii
  have hk' : Known k' y' := by
    obtain ⟨t₀, ht₀⟩ := hy
    exact ⟨ii t₀, fun e x hx => ht₀ (e.comp ii) x (keyPB_trans _ _ _ y y' x ii e hy' hx)⟩
  obtain ⟨β, -, w, hβg, -, hβ, hw, -⟩ := hy'
  have a₂ := (sqOf_calculus _ k K ζ F.X _ _ F.s F.univ _).1 _ _ _ _ _ hyq (⟨hβ, hβg, w, hw⟩ : PolPB y'.P y.P _ β)
  have e : spMap s₀.toRingHom ≫ spMap j ≫ spMap (algebraMap R R₁) ≫ i = spMap ii ≫ spMap q' ≫ i := by
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← spMap_comp, ← spMap_comp, ← spMap_comp, hs₀,
      spMap_comp, Category.assoc]
  rw [e] at a₁
  obtain ⟨ε, hε, -, hl⟩ := (sqOf_calculus _ k K ζ F.X _ (Sp k') F.s F.univ _).2.1 _ _ _ _ a₂ a₁
  exact GlobalTheory.T.potentiallyKnown_of_same_lambdaBundle hL hU k' y' P₀ ε hε hl hk'
end GlobalTheory.KeyFam
