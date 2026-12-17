-- Prove2me | solution 1 for GlobalTheory.TwistFlat.flat_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:20:47.15661+00:00
-- url     : https://prove2.me/submissions/0eb1fa53-a50d-4112-a4f0-1790bee78d8e

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_fb.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LineBundleKernelFlatOfFiniteNoetherianLocal
import Definitions.hex_88.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FlatOfIsFiniteOfFlatLocalizationMaximal
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_5b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjRestrictSnd
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjBySmoothIsProperGeometricallyIntegral
import Definitions.hex_31.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TheoremOfCubeProjectiveAbelianSchemeAffineBase
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_c0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditionalStatement
import Definitions.hex_26.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcR
import Definitions.hex_e7.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionFibreOverPointToBaseChangeStatement
import Definitions.hex_88.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorsFibreOverPointIffFactorsProductStatement
import Definitions.hex_3a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleFamilyAtPointLambdaTrivialStatement
import Definitions.hex_d2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationDifferenceTrivialBaseChangeIffOverAStatement
import Definitions.hex_f8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoFamilyIffLocallyTrivialTranslatiStatement
import Definitions.hex_10.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFiniteTwistedKernelOverAffineParameter
import Theorems.hex_d6.hex_65.Thm_GlobalTheory_TwistFlat_flat_of_isFinite_twist
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_1a.hex_84.Thm_GlobalTheory_AbLaw_CubeAffine_triv_theta_of_isProjBy
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_01.hex_f9.Thm_GlobalTheory_AmpleBaseChange_isProjBy_smooth_isProper_geometricallyIntegral
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e7.hex_f8.Thm_GlobalTheory_ObjDescent_exists_congr
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_7f.hex_cd.Thm_GlobalTheory_SemiRigid_globalFns
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_61.hex_99.Thm_GlobalTheory_T_abelianScheme_laws_unconditional
import Theorems.hex_e3.hex_3f.Thm_GlobalTheory_T_factors_fibreOverPoint_iff_factors_product
import Theorems.hex_f4.hex_bf.Thm_GlobalTheory_T_isClosedImmersion_fibreOverPointToBaseChange
import Theorems.hex_81.hex_c0.Thm_GlobalTheory_T_lineBundleFamilyAtPoint_lambda_trivial
import Theorems.hex_da.hex_8c.Thm_GlobalTheory_T_mumfordBundle_iso_family_iff_locally_trivial_translationDiff
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_T_translationDifference_trivial_baseChange_iff_over_A
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_22.hex_32.Thm_GlobalTheory_UU_TowerEx_exists_congr
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_cd.hex_c9.Thm_GlobalTheory_Vert_FiniteLenTwists_twist
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_b7.hex_da.Thm_GlobalTheory_isAbelianScheme_pullback_obj
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TwistFlat
namespace GlobalTheory.TwistFlat
theorem _root_.solution : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A], IsAbelianScheme A → ∀ L : LB A.left,
    L.IsLB → Out.RelAmple A L → ∀ (T : Over (Sp R)) (N : LB (A ⊗ T).left), Fam A N →
    ∀ (H : Over (Sp R)) (h : H ⟶ A ⊗ T), IsClosedImmersion h.left →
    (∀ (Y : Over (Sp R)) (a : Y ⟶ A) (t : Y ⟶ T), Same A (abelian₂ A L) N a t ↔ ∃ z : Y ⟶ H, z ≫ h = lift a t) →
    ∀ (V : Type) [CommRing V] [IsNoetherianRing V] [IsLocalRing V] (φ : Sp V ⟶ T.left),
    IsFinite (pullback.snd (h ≫ snd A T).left φ) → Flat (pullback.snd (h ≫ snd A T).left φ) := by
  intro R _ A _ hA L hL ha T N hN H h hh hH V _ _ _ φ hfin
  have hB : IsAbelianScheme (bc A φ) := GlobalTheory.isAbelianScheme_pullback_obj _ A hA
  have : IsCommMonObj (bc A φ) := hB.comm
  have hP : IsProjBy (bc A φ).hom :=
    (GlobalTheory.AmpleBaseChange.isProjBy_smooth_isProper_geometricallyIntegral _ A L hA hL ha V (φ ≫ T.hom)
      _ (pullback.fst A.hom (φ ≫ T.hom)) (pullback.snd A.hom (φ ≫ T.hom)) (IsPullback.of_hasPullback _ _)).1
  have hL' : (L.pull (pullback.fst A.hom (φ ≫ T.hom))).IsLB := LB.isLB_pull hL _
  have hO : (twist A φ N).IsLB := pull_isLB hN.isLB _
  refine flat_of_isFinite_twist GlobalTheory.T.abelianScheme_laws_unconditional.1.globalFns V (bc A φ) hB hP _ hL'
    (GlobalTheory.AbLaw.CubeAffine.triv_theta_of_isProjBy GlobalTheory.T.abelianScheme_laws_unconditional.1 _ _ hB hP _ hL') (twist A φ N) hO
    (GlobalTheory.T.lineBundleFamilyAtPoint_lambda_trivial A φ N hN) (ker A φ h) (kerι A φ h) (GlobalTheory.T.isClosedImmersion_fibreOverPointToBaseChange A φ h hh) (fun Y x => ?_) hfin
  rw [GlobalTheory.T.factors_fibreOverPoint_iff_factors_product A φ h Y x, ← hH, GlobalTheory.T.mumfordBundle_iso_family_iff_locally_trivial_translationDiff A T hA L hL N hN]
  exact forall_congr' fun p => exists_congr fun U => and_congr_right' (GlobalTheory.T.translationDifference_trivial_baseChange_iff_over_A A φ L hL N hN.isLB Y x U)
end GlobalTheory.TwistFlat
