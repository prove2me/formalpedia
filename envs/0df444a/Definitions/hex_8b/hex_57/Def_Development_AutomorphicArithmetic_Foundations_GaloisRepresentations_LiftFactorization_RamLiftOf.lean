-- Prove2me | Definitions.hex_8b.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LiftFactorization_RamLiftOf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LiftFactorization_RamLiftOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T02:51:55.52823+00:00
-- url     : https://prove2.me/theorems/8b57efbe-b2a1-5c55-9978-2139c4b37d7c
-- title:
--   Ram Lift Of
-- statement:
--   Definitions and structural lemmas for Ram Lift Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LiftFactorization/RamLiftOf.lean

import Mathlib
import Definitions.hex_fb.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LiftFactorization_PolFalseIff
import Definitions.hex_a7.hex_a5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ArthurClozelStrongTC_7c0088e0946a8312
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_comap
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_df.hex_47.Thm_UpperTheory_CBC_SatakeParameterExistence_cx
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp GlobalTheory.GalCut GlobalTheory.RealGal GlobalTheory.UnitaryBC UpperTheory.V.Published UpperTheory.Gal.UnramifiedFromSplittingCriterion UpperTheory.ConvolutionTheory.Sph
namespace UpperTheory.Gal.AbelianGaloisNormality
def LiftRefl : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (a : ℕ) (π : CuspSub K a), IsLiftUnr π π
def WeakTrans : Prop :=
  ∀ (K M L : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field M] [NumberField M] [IsTotallyComplex M] [Field L]
    [NumberField L] [IsTotallyComplex L] [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L] (a : ℕ)
    (π : CuspSub K a) (P : CuspSub M a) (U : CuspSub L a),
    WeakBC (CG.mk π).HasSat (CG.mk P).HasSat → WeakBC (CG.mk P).HasSat (CG.mk U).HasSat → WeakBC (CG.mk π).HasSat (CG.mk U).HasSat
def UnrFactor : Prop :=
  ∀ (K M L : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field L] [NumberField L] [Algebra K M] [Algebra M L]
    [Algebra K L] [IsScalarTower K M L] (w : HeightOneSpectrum (𝓞 L)), (w.under (𝓞 M)).under (𝓞 K) = w.under (𝓞 K) ∧
    (Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal →
      Algebra.IsUnramifiedAt (𝓞 M) w.asIdeal ∧ Algebra.IsUnramifiedAt (𝓞 K) (w.under (𝓞 M)).asIdeal)
def SplitFactor : Prop :=
  ∀ (K M L : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field L] [NumberField L] [Algebra K M] [Algebra M L]
    [Algebra K L] [IsScalarTower K M L] (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (i : v.adicCompletion K ≃+* w.adicCompletion L), Continuous i →
    (∀ x : K, i (algebraMap K _ x) = algebraMap L _ (algebraMap K L x)) →
    ∃ (u : HeightOneSpectrum (𝓞 M)) (j : v.adicCompletion K ≃+* u.adicCompletion M) (k : u.adicCompletion M ≃+* w.adicCompletion L),
      Continuous j ∧ Continuous k ∧ (∀ x : K, j (algebraMap K _ x) = algebraMap M _ (algebraMap K M x)) ∧
      (∀ x : M, k (algebraMap M _ x) = algebraMap L _ (algebraMap M L x)) ∧ ∀ y, i y = k (j y)
def SplitTrans : Prop :=
  ∀ (K M L : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field M] [NumberField M] [IsTotallyComplex M] [Field L]
    [NumberField L] [IsTotallyComplex L] [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L] (a : ℕ)
    (π : CuspSub K a) (P : CuspSub M a) (U : CuspSub L a),
    UpperTheory.CBC.SplitLift (.cx π) (.cx P) → UpperTheory.CBC.SplitLift (.cx P) (.cx U) → UpperTheory.CBC.SplitLift (.cx π) (.cx U)
def LiftTrans : Prop :=
  ∀ (K M L : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field M] [NumberField M] [IsTotallyComplex M] [Field L]
    [NumberField L] [IsTotallyComplex L] [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L] (a : ℕ)
    (π : CuspSub K a) (P : CuspSub M a) (U : CuspSub L a), IsLiftUnr π P → IsLiftUnr P U → IsLiftUnr π U
def PolLift : Prop :=
  ∀ (E M : Type) [Field E] [NumberField E] [IsCMField E] [Field M] [NumberField M] [IsCMField M] [Algebra E M] (a : ℕ), 1 ≤ a →
    ∀ (π : CuspSub E a) (P : CuspSub M a), WeakBC (CG.mk π).HasSat (CG.mk P).HasSat →
    (∀ τ : M →+* ℂ, (CG.mk P).infChar τ = (CG.mk π).infChar (τ.comp (algebraMap E M))) → ∀ c, Pol c π → Pol c P
def FixLift : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω] [Algebra M Ω]
    [IsScalarTower K M Ω] (g : G K Ω),
    Fixes M g → ∃ g' : G M Ω, AlgEquiv.restrictScalarsHom K g' = g ∧
      ∀ A : ValuationSubring Ω, (g ∈ Dec (F := K) A ↔ g' ∈ Dec (F := M) A) ∧ (g ∈ Ine (F := K) A ↔ g' ∈ Ine (F := M) A)
def PlaceUp : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω] [Algebra M Ω]
    [IsScalarTower K M Ω] (A : ValuationSubring Ω),
    (∀ v : HeightOneSpectrum (𝓞 K), IsPlaceOver A v → ∃ w : HeightOneSpectrum (𝓞 M), w.under (𝓞 K) = v ∧ IsPlaceOver A w) ∧
    ∀ w : HeightOneSpectrum (𝓞 M), IsPlaceOver A w → IsPlaceOver A (w.under (𝓞 K))
def SplTrans : Prop :=
  ∀ (K M L Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field L] [Field Ω] [Algebra K M] [Algebra K Ω]
    [Algebra M Ω] [Algebra L Ω] [IsScalarTower K M Ω] (S : Set (HeightOneSpectrum (𝓞 K))) (T : Set (HeightOneSpectrum (𝓞 M))),
    (∀ w : HeightOneSpectrum (𝓞 M), w.under (𝓞 K) ∈ S → w ∈ T) → Spl Ω M S → Spl Ω L T → Spl Ω L S
def DisjTrans : Prop :=
  ∀ (K M L Ω : Type) [Field K] [Field M] [Field L] [Field Ω] [Algebra K M] [Algebra M L] [Algebra K Ω] [Algebra M Ω] [Algebra L Ω]
    [IsScalarTower K M Ω] [IsScalarTower M L Ω] (N : Subgroup (G K Ω)), Disjoint' M N →
    GlobalTheory.AboveL.SolvDisj L (N.comap (AlgEquiv.restrictScalarsHom K : G M Ω →* G K Ω)) → Disjoint' L N
def OpenComap : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω] [Algebra M Ω]
    [IsScalarTower K M Ω] [IsAlgClosure K Ω] (N : Subgroup (G K Ω)), IsOpen (N : Set (G K Ω)) →
    IsOpen (N.comap (AlgEquiv.restrictScalarsHom K : G M Ω →* G K Ω) : Set (G M Ω))
def RamLift : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [IsCMField K] [Field M] [NumberField M] [IsCMField M] [Field Ω] [Algebra K M]
    [Algebra K Ω] [Algebra M Ω] [IsScalarTower K M Ω] [IsAlgClosure K Ω] [IsGalois K M], (Module.finrank K M).Prime →
    ∀ (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 K)), IsPlaceOver A v → (∃ τ ∈ Ine (F := K) A, ¬ Fixes M τ) →
    ∀ a : ℕ, 1 ≤ a → ∀ (π : CuspSub K a) (B : Multiset ℂˣ), (CG.mk π).HasSat v B →
    ∃ P : CuspSub M a, IsLiftUnr π P ∧ ∀ c, Pol c π → Pol c P
def StrongOf : Prop := LiftUnr → RamSph → GlobalTheory.Published.ArthurClozelStrongTC
end UpperTheory.Gal.AbelianGaloisNormality


