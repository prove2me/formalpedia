-- Prove2me | Definitions.hex_6f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsAbelianSchemeOfIsPrincipal
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_IsAbelianSchemeOfIsPrincipal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T20:57:00.300657+00:00
-- url     : https://prove2.me/theorems/6fa498e5-4000-53e2-a4ac-d0f9ede9223f
-- title:
--   Is Abelian Scheme Of Is Principal
-- statement:
--   Definitions and structural lemmas for Is Abelian Scheme Of Is Principal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsAbelianSchemeOfIsPrincipal.lean

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_92.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_EigenLatticeFibres
import Definitions.hex_fc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralTangentVectorCoordinates
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescription
import Definitions.hex_0f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeFgAndSpanEqTopRingOfIntegers
import Definitions.hex_a0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasis
import Definitions.hex_cf.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieAlgebraEigenDecompositionCMSignature
import Definitions.hex_95.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermitianMetricDifferentialEqOfPairingRelation
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_67.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsOfCmTriplePullback
import Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmTensorSmoothOfRelativeDimension
import Definitions.hex_9e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsInverseIsogenySumOfCmHoms
import Definitions.hex_38.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsogenyOfSurjectivePolAV
import Definitions.hex_d1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AbelianSchemeSurjectiveOfOntoComplexPoints
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Definitions.hex_ac.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CommutatorPairingsEqOfCubeLBPairingIso
import Definitions.hex_10.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsRigTransport
import Definitions.hex_1f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatOfIsFiniteOfFlatGeometricFibres
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulAFiniteFlatSurjectiveEtale
import Definitions.hex_c0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditionalStatement
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_8b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SemiAbelianHomExtensionDvr
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Theorems.hex_aa.hex_29.Thm_GlobalTheory_AHWeil_dim_eq
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_b5.hex_52.Thm_GlobalTheory_AbLaw_MulN_isPullback_baseChange
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_6a.hex_bc.Thm_GlobalTheory_AbelianDim_exists_relDim_of_connected
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_51.hex_56.Thm_GlobalTheory_AbelianProjective_exists_point
import Theorems.hex_29.hex_b0.Thm_GlobalTheory_CM_EigDec_eigen_decomposition
import Theorems.hex_67.hex_15.Thm_GlobalTheory_CM_TenDim_exists_isLieBasis
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_d3.hex_e6.Thm_GlobalTheory_GeomSurj_exists_lift_of_surjective
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_b8.hex_0c.Thm_GlobalTheory_KeyPow_exists_isLieBasis
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_01.hex_bc.Thm_GlobalTheory_LamF_IsogSum_comp_prod
import Theorems.hex_f7.hex_60.Thm_GlobalTheory_LamF_IsogSum_exists_point
import Theorems.hex_23.hex_d7.Thm_GlobalTheory_LamF_IsogSum_isMonHom_of_points
import Theorems.hex_fb.hex_ce.Thm_GlobalTheory_LamF_exists_inverse_isogeny_ringOfIntegers
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_fd.hex_f5.Thm_GlobalTheory_OntoSurj_surjective_of_onto_complex_points
import Theorems.hex_1f.hex_86.Thm_GlobalTheory_OpenSubgroupScheme_exists_point
import Theorems.hex_78.hex_e3.Thm_GlobalTheory_PairingFibre_lamEq_weilEq_over_ring
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_85.hex_da.Thm_GlobalTheory_PairingScheme_weilIs_iff_of_lamEq
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_PolBaseChange_lbIso_refl
import Theorems.hex_28.hex_4e.Thm_GlobalTheory_PolPull_isAbelianScheme_of_isGrpPullback
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_94.hex_7b.Thm_GlobalTheory_ProjSpace_isPullback_baseChange
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_11.hex_c1.Thm_GlobalTheory_SecTwist_lbIso_refl
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_ac.hex_de.Thm_GlobalTheory_SurjIsogeny_eq_bot_of_comap_eq_bot
import Theorems.hex_61.hex_99.Thm_GlobalTheory_T_abelianScheme_laws_unconditional
import Theorems.hex_47.hex_e3.Thm_GlobalTheory_T_exists_polarisedAbelianScheme_power
import Theorems.hex_6f.hex_0f.Thm_GlobalTheory_T_exists_prod_polAV_add_g
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_07.hex_c2.Thm_GlobalTheory_flat_of_isFinite_of_flat_geometric_fibres
import Theorems.hex_90.hex_1c.Thm_GlobalTheory_homExtension_semiAbelian_dvr_unconditional
import Theorems.hex_4a.hex_ae.Thm_GlobalTheory_isogeny_of_surjective_of_dim_eq
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_6c.hex_b3.Thm_GlobalTheory_lbIso_refl
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_13.hex_43.Thm_GlobalTheory_thetaUnifAV_all
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_da.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_isLieBasis
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_0e.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_of_iso
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_bb.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_dim
import Theorems.hex_55.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_CubeCoordinateSums_comp_prod
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply


set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory.CM GlobalTheory.IndefiniteRowSideFullHecke
noncomputable section
namespace GlobalTheory.CMSharedCompare
section Comb
variable {R : Type} [CommRing R]
end Comb
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]
section Vec
variable {t : SAB H (Sp (𝓞 K))} (G : EigenLatticeFibres.GenFib t)
end Vec
structure Partner {T : PAT H (Sp (𝓞 K))} (F : GenFib T.pol) where

  tK : SAB H (Sp K)

  m : SABMap tK T.t (spMap (algebraMap (𝓞 K) K))

  v : Fin F.P₀.g → (epsR K ⟶ tK.G)
  basis : IsLieBasis v
  same : ∀ i, (v i).left ≫ m.φ = (F.v i).left ≫ F.φ
variable {T T' : PAT H (Sp (𝓞 K))}
abbrev Partner.fib {F : GenFib T.pol} (Q : Partner F) : EigenLatticeFibres.GenFib T.t := ⟨Q.tK, Q.m, F.P₀.g, Q.v, Q.basis⟩
namespace Partner
variable {F : GenFib T.pol} {F' : GenFib T'.pol} (Q : Partner F) (Q' : Partner F')
end Partner
section Metric
variable {T : PAT H (Sp (𝓞 K))} {F : GenFib T.pol} (Q : Partner F)
end Metric
section Embeddings
theorem injective_of_charZero {k : Type} [CommRing k] [CharZero k] (β : 𝓞 K →+* k) : Function.Injective β := by
  rw [RingHom.injective_iff_ker_eq_bot]
  refine Ideal.eq_bot_of_comap_eq_bot (R := ℤ) (eq_bot_iff.2 fun n hn => ?_)
  simpa [RingHom.mem_ker] using hn
theorem mapRingHom_bijective (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K] :
    Function.Bijective (RingOfIntegers.mapRingHom : (E →+* K) → (𝓞 E →+* 𝓞 K)) := by
  refine ⟨fun f g e => IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 E)) (RingHom.ext fun a => ?_), fun τ => ?_⟩
  · exact congrArg (fun x : 𝓞 E →+* 𝓞 K => (x a : K)) e
  · have hi := injective_of_charZero ((algebraMap (𝓞 K) K).comp τ)
    exact ⟨IsFractionRing.lift hi, RingHom.ext fun a => Subtype.ext (IsFractionRing.lift_algebraMap hi a)⟩
theorem splits_iff (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K] :
    Splits E K ↔ EigenLatticeFibres.SplitsE E K := by
  rw [Splits, EigenLatticeFibres.SplitsE, Nat.card_eq_of_bijective _ (mapRingHom_bijective E K)]
theorem hasSig_iff {G : Over (Sp (𝓞 K))} [GrpObj G] (act : OAct (𝓞 E) G) (ρ : 𝓞 K) (p q : ℕ) :
    CMCurveHermitianForms.HasSig H p q act ρ ↔ ρ ^ 2 = -(H.d : 𝓞 K) ∧ HasType H act ρ p q :=
  and_congr_right fun _ => ⟨fun h k _ _ β hβ =>
    have : CharZero k := charZero_of_injective_ringHom hβ
    h k β, fun h k _ _ _ β => h k β (injective_of_charZero β)⟩
end Embeddings
section Isogeny
theorem isFinFlatSurj_of_onto (σ : K →+* ℂ) (P P' : Out.PolAV (Sp (𝓞 K))) (Φ : P.A ⟶ P'.A) (hg : P.g = P'.g)
    [hΦ : IsMonHom Φ] (h : ∀ y : Over.mk (spMap (σ.comp (algebraMap (𝓞 K) K))) ⟶ P'.A,
      ∃ x : Over.mk (spMap (σ.comp (algebraMap (𝓞 K) K))) ⟶ P.A, y = x ≫ Φ) : EigenLatticeFibres.IsFinFlatSurj Φ := by
  have hL := GlobalTheory.T.abelianScheme_laws_unconditional.1
  have hs := (OntoSurj.surjective_of_onto_complex_points _ _ (injective_of_charZero _) _ _ Φ P'.isAb P.isAb h).1
  obtain ⟨N, ψ, hN, -, h₁, -⟩ := LamF.exists_inverse_isogeny_ringOfIntegers thetaUnifAV_all hL
    homExtension_semiAbelian_dvr_unconditional K σ P P' Φ hg hΦ h
  have := P.isAb.proper
  have := P'.isAb.proper
  have := P.isAb.smooth
  have := P.isAb.comm
  have : IsSeparated ψ.left := by
    have : IsSeparated (ψ.left ≫ P.A.hom) := by rw [Over.w]; infer_instance
    exact IsSeparated.of_comp ψ.left P.A.hom
  have hf : IsFinite Φ.left := by
    have : IsFinite (Φ.left ≫ ψ.left) := by
      rw [← Over.comp_left, h₁]
      exact (hL.mulN _ P N hN).1
    exact IsFinite.of_comp Φ.left ψ.left
  refine ⟨hf, flat_of_isFinite_of_flat_geometric_fibres _ _ _ Φ inferInstance inferInstance hf fun k _ _ t => ?_, hs⟩
  refine (isogeny_of_surjective_of_dim_eq hL k
    (TorsionTauCompare.polOfPullback P _ (isGrpPullback_pullback P.A t)) _ ((Over.pullback t).map Φ)
    (PolPull.isAbelianScheme_of_isGrpPullback P'.isAb (isGrpPullback_pullback P'.A t)) ?_
    (inferInstanceAs (IsMonHom ((Over.pullback t).map Φ)))
    (MorphismProperty.of_isPullback (P := @Surjective) (AbLaw.MulN.isPullback_baseChange t Φ) hs)).2.1
  exact (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback (isGrpPullback_pullback P'.A t).1
    (hg ▸ P'.smoothDim)
theorem comp_sumMap {S : Scheme.{0}} {A A' B Z : Over S} [GrpObj B] [IsCommMonObj B] {p q : ℕ} (f : Fin p → (A ⟶ B))
    (f' : Fin q → (A' ⟶ B)) (x : Z ⟶ (∏ᶜ fun _ : Fin p => A) ⊗ (∏ᶜ fun _ : Fin q => A')) :
    x ≫ EigenLatticeFibres.sumMap f f' = (∏ i, (x ≫ fst _ _ ≫ Pi.π _ i) ≫ f i) * ∏ j, (x ≫ snd _ _ ≫ Pi.π _ j) ≫ f' j := by
  simp only [EigenLatticeFibres.sumMap, EigenLatticeFibres.sumPow, List.prod_ofFn, MonObj.comp_mul, LamF.IsogSum.comp_prod, Category.assoc]
theorem isFinFlatSurj_sumMap_iff (σ : K →+* ℂ) (A A' B : Out.PolAV (Sp (𝓞 K))) [IsCommMonObj B.A] {p q : ℕ}
    (f : Fin p → (A.A ⟶ B.A)) (f' : Fin q → (A'.A ⟶ B.A)) (hf : ∀ i, IsMonHom (f i)) (hf' : ∀ i, IsMonHom (f' i))
    (hg : B.g = p * A.g + q * A'.g) :
    EigenLatticeFibres.IsFinFlatSurj (EigenLatticeFibres.sumMap f f') ↔ ∀ y : Over.mk (spMap (σ.comp (algebraMap (𝓞 K) K))) ⟶ B.A,
      ∃ (x : Fin p → (_ ⟶ A.A)) (x' : Fin q → (_ ⟶ A'.A)), y = (∏ i, x i ≫ f i) * ∏ j, x' j ≫ f' j := by
  constructor
  · rintro ⟨h₁, -, h₃⟩ y
    obtain ⟨z, hz⟩ := GeomSurj.exists_lift_of_surjective (EigenLatticeFibres.sumMap f f').left y.left
    let x : Over.mk (spMap (σ.comp (algebraMap (𝓞 K) K))) ⟶ (∏ᶜ fun _ : Fin p => A.A) ⊗ (∏ᶜ fun _ : Fin q => A'.A) :=
      Over.homMk z (by rw [← Over.w (EigenLatticeFibres.sumMap f f'), ← Category.assoc, ← hz]; exact Over.w y)
    exact ⟨_, _, (Over.OverMorphism.ext hz : y = x ≫ _).trans (comp_sumMap f f' x)⟩
  · intro hs
    obtain ⟨P, pP, hP⟩ := GlobalTheory.T.exists_polarisedAbelianScheme_power (𝓞 K) A p
    obtain ⟨P', pP', hP'⟩ := GlobalTheory.T.exists_polarisedAbelianScheme_power (𝓞 K) A' q
    obtain ⟨Q, u, v, hu, hv, huv, hQ⟩ := GlobalTheory.T.exists_prod_polAV_add_g GlobalTheory.T.abelianScheme_laws_unconditional.1 (𝓞 K) P P'
    have := pP.hom
    have := pP'.hom
    have := Q.isAb.comm
    have := A.isAb.comm
    have := A'.isAb.comm
    let a := pP.lim.conePointUniqueUpToIso (productIsProduct fun _ : Fin p => A.A)
    let b := pP'.lim.conePointUniqueUpToIso (productIsProduct fun _ : Fin q => A'.A)
    have ha : ∀ i, a.hom ≫ Pi.π _ i = pP.pr i := fun i =>
      pP.lim.conePointUniqueUpToIso_hom_comp (productIsProduct fun _ : Fin p => A.A) ⟨i⟩
    have hb : ∀ i, b.hom ≫ Pi.π _ i = pP'.pr i := fun i =>
      pP'.lim.conePointUniqueUpToIso_hom_comp (productIsProduct fun _ : Fin q => A'.A) ⟨i⟩
    let e : Q.A ≅ (∏ᶜ fun _ : Fin p => A.A) ⊗ (∏ᶜ fun _ : Fin q => A'.A) := asIso (lift u v) ≪≫ (a ⊗ᵢ b)
    have e₁ : e.hom ≫ fst _ _ = u ≫ a.hom := by simp [e]
    have e₂ : e.hom ≫ snd _ _ = v ≫ b.hom := by simp [e]
    have hΦ : ∀ {Z : Over (Sp (𝓞 K))} (x : Z ⟶ Q.A), x ≫ e.hom ≫ EigenLatticeFibres.sumMap f f' =
        (∏ i, (x ≫ u ≫ pP.pr i) ≫ f i) * ∏ i, (x ≫ v ≫ pP'.pr i) ≫ f' i := fun x => by
      rw [← Category.assoc, comp_sumMap]
      simp only [Category.assoc, reassoc_of% e₁, reassoc_of% e₂, ← ha, ← hb]
    have hm : IsMonHom (e.hom ≫ EigenLatticeFibres.sumMap f f') := LamF.IsogSum.isMonHom_of_points _ fun Z x y => by
      simp only [hΦ, MonObj.mul_comp, Finset.prod_mul_distrib]
      exact mul_mul_mul_comm _ _ _ _
    obtain ⟨h₁, h₂, h₃⟩ := isFinFlatSurj_of_onto σ Q B (e.hom ≫ EigenLatticeFibres.sumMap f f') (by rw [hQ, hP, hP', hg])
      fun y => by
        obtain ⟨x, x', hx⟩ := hs y
        obtain ⟨z, hz, hz'⟩ := LamF.IsogSum.exists_point pP pP' u v x x'
        exact ⟨z, by rw [hΦ, hx]; simp only [hz, hz']⟩
    have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
    have he : (EigenLatticeFibres.sumMap f f').left = e.inv.left ≫ (e.hom ≫ EigenLatticeFibres.sumMap f f').left := by
      rw [← Over.comp_left, e.inv_hom_id_assoc]
    unfold EigenLatticeFibres.IsFinFlatSurj
    rw [he]
    exact ⟨inferInstance, inferInstance, inferInstance⟩
end Isogeny
section Object
theorem polId_iff (σ : K →+* ℂ) (A B : PAT H (Sp (𝓞 K))) (f : A.t.G ⟶ B.t.G) (hf : IsMonHom f) (h : 𝓞 E) :
    EigenLatticeFibres.PolId f h ↔ WeilEq B.t.PP.L f f A.t.PP.L (A.t.act.act h) (𝟙 _) (spMap (σ.comp (algebraMap (𝓞 K) K))) := by
  refine ⟨fun w n x y c hn hx hy => w n hn _ x y hx hy (unitOn c), fun w k hk Z x y hx hy c => ?_⟩
  have hL := GlobalTheory.T.abelianScheme_laws_unconditional.1
  have h₁ : IsMonHom (𝟙 A.pol.A) := inferInstance
  exact PairingScheme.weilIs_iff_of_lamEq hL (𝓞 K) A.pol A.pol B.pol A.pol _ _ _ _ hf hf (A.t.act.hom h) h₁
    ((PairingFibre.lamEq_weilEq_over_ring hL (𝓞 K) A.pol A.pol B.pol A.pol _ _ _ _ hf hf (A.t.act.hom h) h₁ ℂ
      (σ.comp (algebraMap (𝓞 K) K))).2 inferInstance (injective_of_charZero _) w) Z k x y c hk hx hy
theorem isLinHom_iff {S : Scheme.{0}} {t t' : SAB H S} (f : t.G ⟶ t'.G) :
    EigenLatticeFibres.IsLinHom f ↔ Serre.IsLinearHom t.act t'.act f :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
theorem isPrincipal {S : Scheme.{0}} (T : PAT H S) : CMCurveHermitianForms.IsPrincipal T.t := ⟨T.ab.proper, T.ample, T.ktriv⟩
theorem isAbelianScheme_of_isPrincipal {S : Scheme.{0}} {t : SAB H S} (h : CMCurveHermitianForms.IsPrincipal t) :
    IsAbelianScheme t.G := ⟨t.semi.comm, t.semi.smooth, h.proper, t.semi.geomConnected⟩
theorem exists_dim {t : SAB H (Sp (𝓞 K))} (h : CMCurveHermitianForms.IsPrincipal t) : ∃ g, SmoothOfRelativeDimension g t.G.hom :=
  have : ConnectedSpace (Sp (𝓞 K)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum (𝓞 K)))
  AbelianDim.exists_relDim_of_connected t.G (isAbelianScheme_of_isPrincipal h)
def patOf (t : SAB H (Sp (𝓞 K))) (h : CMCurveHermitianForms.IsPrincipal t) : PAT H (Sp (𝓞 K)) where
  t := t
  ab := isAbelianScheme_of_isPrincipal h
  g := (exists_dim h).choose
  dim := (exists_dim h).choose_spec
  sym := by
    obtain ⟨-, w, hw, -⟩ := t.sym
    exact fun _ => ⟨⊤, trivial, gen_of_iso ((isGen_iff w).1 hw) _⟩
  ample := h.ample
  ktriv := h.ktriv
theorem nonempty_genFib (P : Out.PolAV (Sp (𝓞 K))) : Nonempty (GenFib P) := by
  have := P.isAb.comm
  have h := isGrpPullback_pullback P.A (spMap (algebraMap (𝓞 K) K))
  obtain ⟨v, hv⟩ := TenDim.exists_isLieBasis _ (TorsionTauCompare.polOfPullback P _ h).smoothDim
  exact ⟨⟨TorsionTauCompare.polOfPullback P _ h, _, ⟨rfl, h, PolBaseChange.lbIso_refl (pull_isLB P.isLB _)⟩, v, hv⟩⟩
theorem dim_eq {ρ : 𝓞 K} {p q : ℕ} (T : PAT H (Sp (𝓞 K))) (hs : Splits E K) (ht : HasType H T.t.act ρ p q)
    (hρ : ρ ^ 2 = -(H.d : 𝓞 K)) : T.g = Module.finrank ℚ E / 2 * (p + q) := by
  obtain ⟨F⟩ := nonempty_genFib T.pol
  exact (EigDec.eigen_decomposition E H K ρ T F p q hs ht hρ).2.2.2.1
theorem prod_ofFn_sum {M : Type} [CommMonoid M] {p q : ℕ} (f : Fin p ⊕ Fin q → M) :
    (List.ofFn fun i : Fin (p + q) => f (finSumFinEquiv.symm i)).prod = (∏ i, f (Sum.inl i)) * ∏ j, f (Sum.inr j) := by
  rw [List.prod_ofFn, Equiv.prod_comp finSumFinEquiv.symm f, Fintype.prod_sum_type]
theorem isog_iff {ρ : 𝓞 K} {p q : ℕ} (σ : K →+* ℂ) (hs : Splits E K) (hρ : ρ ^ 2 = -(H.d : 𝓞 K))
    (A : Bool → PAT H (Sp (𝓞 K))) (B : PAT H (Sp (𝓞 K))) (h₁ : HasType H (A true).t.act ρ 1 0)
    (h₂ : HasType H (A false).t.act ρ 0 1) (h₃ : HasType H B.t.act ρ p q)
    (φ : ∀ j : Fin p ⊕ Fin q, (A j.isLeft).t.G ⟶ B.t.G) (hφ : ∀ j, IsMonHom (φ j)) :
    EigenLatticeFibres.IsFinFlatSurj (EigenLatticeFibres.sumMap (A := (A true).t.G) (A' := (A false).t.G) (fun i => φ (Sum.inl i))
      fun j => φ (Sum.inr j)) ↔
    ∀ y : Over.mk (spMap (σ.comp (algebraMap (𝓞 K) K))) ⟶ B.t.G,
      ∃ x : ∀ j : Fin p ⊕ Fin q, Over.mk (spMap (σ.comp (algebraMap (𝓞 K) K))) ⟶ (A j.isLeft).t.G,
        y = (List.ofFn fun i : Fin (p + q) => x (finSumFinEquiv.symm i) ≫ φ (finSumFinEquiv.symm i)).prod := by
  refine (isFinFlatSurj_sumMap_iff σ (A true).pol (A false).pol B.pol _ _ (fun i => hφ (Sum.inl i))
    (fun i => hφ (Sum.inr i)) ?_).trans (forall_congr' fun y => ⟨?_, ?_⟩)
  · change B.g = p * (A true).g + q * (A false).g
    rw [dim_eq _ hs h₁ hρ, dim_eq _ hs h₂ hρ, dim_eq _ hs h₃ hρ]
    ring
  · rintro ⟨x, x', h⟩
    exact ⟨fun j => Sum.rec (motive := fun j => _ ⟶ (A j.isLeft).t.G) x x' j,
      h.trans (prod_ofFn_sum fun j => Sum.rec (motive := fun j => _ ⟶ (A j.isLeft).t.G) x x' j ≫ φ j).symm⟩
  · rintro ⟨x, h⟩
    exact ⟨fun i => x (Sum.inl i), fun i => x (Sum.inr i), h.trans (prod_ofFn_sum fun j => x j ≫ φ j)⟩
variable {ρ : 𝓞 K} {σ₁ : K →+* ℂ} {p q : ℕ}
def toIndefiniteRowSideFullHecke (X : CMObj H K ρ σ₁ p q) : EigenLatticeFibres.CMObj H K ρ p q where
  A := (X.A true).t
  A' := (X.A false).t
  B := X.B.t
  prinA := isPrincipal _
  prinA' := isPrincipal _
  prinB := isPrincipal _
  sigA := (hasSig_iff _ _ _ _).2 ⟨X.ρ_sq, X.typeP⟩
  sigA' := (hasSig_iff _ _ _ _).2 ⟨X.ρ_sq, X.typeM⟩
  sigB := (hasSig_iff _ _ _ _).2 ⟨X.ρ_sq, X.typeB⟩
  ph i := X.φ (Sum.inl i)
  ph' j := X.φ (Sum.inr j)
  lin i := (isLinHom_iff _).2 (X.lin (Sum.inl i))
  lin' j := (isLinHom_iff _).2 (X.lin (Sum.inr j))
  isog := (isog_iff σ₁ X.split X.ρ_sq X.A X.B X.typeP X.typeM X.typeB X.φ fun j => (X.lin j).1).2 X.onto
  h i := X.hh (Sum.inl i)
  h' j := X.hh (Sum.inr j)
  pol i := (polId_iff σ₁ (X.A true) X.B _ (X.lin (Sum.inl i)).1 _).2 (X.weil (Sum.inl i))
  pol' j := (polId_iff σ₁ (X.A false) X.B _ (X.lin (Sum.inr j)).1 _).2 (X.weil (Sum.inr j))
def pure (Y : EigenLatticeFibres.CMObj H K ρ p q) : Bool → PAT H (Sp (𝓞 K))
  | true => patOf Y.A Y.prinA
  | false => patOf Y.A' Y.prinA'
def homs (Y : EigenLatticeFibres.CMObj H K ρ p q) : ∀ j : Fin p ⊕ Fin q, (pure Y j.isLeft).t.G ⟶ Y.B.G
  | Sum.inl i => Y.ph i
  | Sum.inr j => Y.ph' j
theorem homs_lin (Y : EigenLatticeFibres.CMObj H K ρ p q) : ∀ j, Serre.IsLinearHom (pure Y j.isLeft).t.act Y.B.act (homs Y j)
  | Sum.inl i => (isLinHom_iff _).1 (Y.lin i)
  | Sum.inr j => (isLinHom_iff _).1 (Y.lin' j)
def split_model_to_place_model (hs : EigenLatticeFibres.SplitsE E K) (σ₁ : K →+* ℂ) (Y : EigenLatticeFibres.CMObj H K ρ p q) : CMObj H K ρ σ₁ p q where
  split := (splits_iff E K).2 hs
  ρ_sq := Y.sigB.1
  A := pure Y
  B := patOf Y.B Y.prinB
  typeP := ((hasSig_iff _ _ _ _).1 Y.sigA).2
  typeM := ((hasSig_iff _ _ _ _).1 Y.sigA').2
  typeB := ((hasSig_iff _ _ _ _).1 Y.sigB).2
  hh := Sum.elim Y.h Y.h'
  φ := homs Y
  lin := homs_lin Y
  onto := (isog_iff σ₁ ((splits_iff E K).2 hs) Y.sigB.1 (pure Y) (patOf Y.B Y.prinB) ((hasSig_iff _ _ _ _).1 Y.sigA).2
    ((hasSig_iff _ _ _ _).1 Y.sigA').2 ((hasSig_iff _ _ _ _).1 Y.sigB).2 (homs Y) fun j => (homs_lin Y j).1).1 Y.isog
  weil
    | Sum.inl i => (polId_iff σ₁ (patOf Y.A Y.prinA) (patOf Y.B Y.prinB) _ (Y.lin i).1 _).1 (Y.pol i)
    | Sum.inr j => (polId_iff σ₁ (patOf Y.A' Y.prinA') (patOf Y.B Y.prinB) _ (Y.lin' j).1 _).1 (Y.pol' j)
theorem pat_ext {S : Scheme.{0}} {T T' : PAT H S} (h : T.t = T'.t) (hg : T.g = T'.g) : T = T' := by
  cases T
  cases T'
  cases h
  cases hg
  rfl
theorem toCMObj_injective : Function.Injective (toIndefiniteRowSideFullHecke : CMObj H K ρ σ₁ p q → _) := by
  intro X X' h
  have hA : X.A = X'.A := funext fun
    | true => pat_ext (congrArg EigenLatticeFibres.CMObj.A h)
      ((dim_eq _ X.split X.typeP X.ρ_sq).trans (dim_eq _ X.split X'.typeP X.ρ_sq).symm)
    | false => pat_ext (congrArg EigenLatticeFibres.CMObj.A' h)
      ((dim_eq _ X.split X.typeM X.ρ_sq).trans (dim_eq _ X.split X'.typeM X.ρ_sq).symm)
  have hB : X.B = X'.B := pat_ext (congrArg EigenLatticeFibres.CMObj.B h)
    ((dim_eq _ X.split X.typeB X.ρ_sq).trans (dim_eq _ X.split X'.typeB X.ρ_sq).symm)
  obtain ⟨_, _, A, B, _, _, _, hh, φ, _, _, _⟩ := X
  obtain ⟨_, _, A', B', _, _, _, hh', φ', _, _, _⟩ := X'
  cases hA
  cases hB
  unfold toIndefiniteRowSideFullHecke at h
  injection h with _ _ _ h₁ h₂ h₃ h₄
  obtain rfl : φ = φ' := funext fun
    | Sum.inl i => congrFun h₁ i
    | Sum.inr i => congrFun h₂ i
  obtain rfl : hh = hh' := funext fun
    | Sum.inl i => congrFun h₃ i
    | Sum.inr i => congrFun h₄ i
  rfl
def cmObjEquiv (H : Host E) (K : Type) [Field K] [NumberField K] (ρ : 𝓞 K) (σ₁ : K →+* ℂ) (p q : ℕ) :
    CMObj H K ρ σ₁ p q ≃ {_Y : EigenLatticeFibres.CMObj H K ρ p q // EigenLatticeFibres.SplitsE E K} where
  toFun X := ⟨toIndefiniteRowSideFullHecke X, (splits_iff E K).1 X.split⟩
  invFun Y := split_model_to_place_model Y.2 σ₁ Y.1
  left_inv _ := toCMObj_injective rfl
  right_inv _ := rfl
end Object
end GlobalTheory.CMSharedCompare


