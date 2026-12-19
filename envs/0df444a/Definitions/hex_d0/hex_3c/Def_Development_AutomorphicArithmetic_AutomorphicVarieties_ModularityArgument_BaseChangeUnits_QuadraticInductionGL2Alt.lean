-- Prove2me | Definitions.hex_d0.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_QuadraticInductionGL2Alt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_QuadraticInductionGL2Alt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T14:14:19.874372+00:00
-- url     : https://prove2.me/theorems/d03c8bb8-3134-54a0-91fa-7fa3d77aece2
-- title:
--   Quadratic Induction GL2 Alt
-- statement:
--   Definitions and structural lemmas for Quadratic Induction GL2 Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/BaseChangeUnits/QuadraticInductionGL2Alt.lean

import Definitions.hex_2f.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_QuadraticSplitting_QuadSplit
import Definitions.hex_1e.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_ArthurClozelDescent
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_22.hex_2b.Thm_Formalism_GM_M_SSD_Good_prod
import Theorems.hex_99.hex_fb.Thm_Formalism_GM_M_SSD_SFree_prod
import Theorems.hex_b7.hex_4a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_prod
import Theorems.hex_b9.hex_7f.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_prod
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_5d.hex_b5.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_prod
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_ba.hex_e7.Thm_Formalism_L2_Col_KernelArgumentHypothesisScalar_prod
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_5a.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sat
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3e.hex_5c.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_prod
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_43.hex_07.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_prod
import Theorems.hex_a7.hex_10.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_prod
import Theorems.hex_28.hex_36.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMono_prod
import Theorems.hex_78.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_prod
import Theorems.hex_64.hex_c8.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_prod
import Theorems.hex_3c.hex_75.Thm_Formalism_MainNotions_ExistsIdealDenominator_Per_prod
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_83.hex_d4.Thm_Formalism_MainNotions_PlaneGram_CostOK_prod
import Theorems.hex_30.hex_2c.Thm_Formalism_MainNotions_PlaneGram_Slope_prod
import Theorems.hex_a2.hex_0e.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_prod
import Theorems.hex_a9.hex_3b.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_CoefHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_5e.hex_ab.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_prod_eef26cbcc0b2
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_91.hex_c5.Thm_PI_LocLatSat_UnitaryGroupMassFormula_sat
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.GalOfCusp
open UpperTheory.V.Af UpperTheory.V.Sd UpperTheory.V.Ws UpperTheory.V.Published UpperTheory.V.Base
namespace UpperTheory.V.Z.Bc
section Sys
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def IndSys (sat : HeightOneSpectrum (𝓞 E) → Multiset ℂˣ → Prop) (satP : HeightOneSpectrum (𝓞 F) → Multiset ℂˣ → Prop) : Prop :=
  ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite,
    (∀ w' : HeightOneSpectrum (𝓞 E), w' ≠ w → w'.under (𝓞 F) = w.under (𝓞 F) →
      ∃ B B', sat w B ∧ sat w' B' ∧ satP (w.under (𝓞 F)) (B + B')) ∧
    (normV w = normV (w.under (𝓞 F)) ^ 2 → ∃ B B' : Multiset ℂˣ, sat w (B'.map (· ^ 2)) ∧
      B = B' + B'.map (fun b => -b) ∧ satP (w.under (𝓞 F)) B)
end Sys
def IndCh {Γ Γ' k : Type} [Group Γ] [Group Γ'] [Field k] (e : Γ' →* Γ) (r : Γ' →* GL (Fin 2) k) (R : Γ →* GL (Fin 4) k) : Prop :=
  ∀ t : Γ, t ∉ e.range →
    (∀ g g' : Γ', e g' = t⁻¹ * e g * t → (R (e g) : Matrix (Fin 4) (Fin 4) k).charpoly =
      (r g : Matrix (Fin 2) (Fin 2) k).charpoly * (r g' : Matrix (Fin 2) (Fin 2) k).charpoly) ∧
    ∀ g : Γ', e g = t * t →
      (R t : Matrix (Fin 4) (Fin 4) k).charpoly = (r g : Matrix (Fin 2) (Fin 2) k).charpoly.comp (X ^ 2)
section Defs
variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
def IndFin (P : TR.CuspSub ℚ (2 * 2)) (π : TR.CuspSub E 2) : Prop := IndSys π.HasSat P.HasSat
def MixWt (π : TR.CuspSub E 2) : Prop :=
  ∃ (m m' : Fin 2 → ℤ) (v v' : InfinitePlace E), v ≠ v' ∧ π.HasInfChar v (infOf m) ∧ π.HasInfChar v' (infOf m') ∧
    Function.Injective ![m 0, m 1, m' 0, m' 1]
def CentQ (π : TR.CuspSub E 2) : Prop :=
  ∃ ω : HChar ℚ, ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, ω.UnrAt (w.under (𝓞 ℚ)) ∧ ∀ f : ℕ,
    normV w = normV (w.under (𝓞 ℚ)) ^ f → ∃ B, π.HasSat w B ∧ B.prod = ω.val (w.under (𝓞 ℚ)) ^ f
end Defs
def IndWeakQ : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E], Module.finrank ℚ E = 2 → ∀ π : TR.CuspSub E 2, MixWt π →
    ∃ P : TR.CuspSub ℚ (2 * 2), IndFin P π
def IndWeakQd : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E], Module.finrank ℚ E = 2 → ∀ π : TR.CuspSub E 2, MixWt π → CentQ π →
    ∃ P : TR.CuspSub ℚ (2 * 2), IndFin P π
def InfOfL : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E], Module.finrank ℚ E = 2 →
    ∀ (P : TR.CuspSub ℚ (2 * 2)) (π : TR.CuspSub E 2), IndFin P π →
    ∀ (v v' : InfinitePlace E) (u : InfinitePlace ℚ) (m m' M : Multiset ℂ), v ≠ v' → π.HasInfChar v m → π.HasInfChar v' m' →
      P.HasInfChar u M → M = m + m'
def InfOfLU : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E], Module.finrank ℚ E = 2 →
    ∀ (P : TR.CuspSub ℚ (2 * 2)) (π : TR.CuspSub E 2), Lit.IsUnitaryR P → Lit.IsUnitaryR π → IndFin P π →
    ∀ (v v' : InfinitePlace E) (u : InfinitePlace ℚ) (m m' M : Multiset ℂ), v ≠ v' → π.HasInfChar v m → π.HasInfChar v' m' →
      P.HasInfChar u M → M = m + m'
def QuadraticInductionGL2 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E], Module.finrank ℚ E = 2 → ∀ π : TR.CuspSub E 2, MixWt π → CentQ π →
    ∃ P : TR.CuspSub ℚ (2 * 2), IndFin P π ∧ ∀ (v v' : InfinitePlace E) (u : InfinitePlace ℚ) (m m' : Multiset ℂ), v ≠ v' →
      π.HasInfChar v m → π.HasInfChar v' m' → P.HasInfChar u (m + m')
def IndAutL : Prop := S2.AllInd fun T ι R _ => IsAutC ι (R.comp (resQ T.L))
def MixWtC (K : Type) [Field K] {M : Type} [Field M] [NumberField M] [IsTotallyComplex M] [Algebra K M] (π : CuspSub M 2) : Prop :=
  ∀ φ : K →+* ℂ, ∃ (m m' : Fin 2 → ℤ) (τ τ' : M →+* ℂ), τ ≠ τ' ∧ τ.comp (algebraMap K M) = φ ∧ τ'.comp (algebraMap K M) = φ ∧
    π.HasInfChar τ (infOf m) ∧ π.HasInfChar τ' (infOf m') ∧ Function.Injective ![m 0, m 1, m' 0, m' 1]
def IndC : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field M] [NumberField M] [IsTotallyComplex M] [Algebra K M],
    Module.finrank K M = 2 → ∀ π : CuspSub M 2, MixWtC K π →
    ∃ P : CuspSub K (2 * 2), IndSys (CG.mk π).HasSat (CG.mk P).HasSat ∧ ∀ (τ τ' : M →+* ℂ) (m m' : Multiset ℂ), τ ≠ τ' →
      τ.comp (algebraMap K M) = τ'.comp (algebraMap K M) → π.HasInfChar τ m → π.HasInfChar τ' m' →
      P.HasInfChar (τ.comp (algebraMap K M)) (m + m')
def IndAutC : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field M] [NumberField M] [IsTotallyComplex M] [Field Ω]
    [Algebra K M] [Algebra K Ω] [Algebra M Ω] [IsScalarTower K M Ω] [IsAlgClosure M Ω], Module.finrank K M = 2 →
    ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (π : CuspSub M 2) (r : G M Ω →* GL (Fin 2) (Qbar l)), AttC ι r π → MixWtC K π →
    ∀ R : G K Ω →* GL (Fin 4) (Qbar l), IsSSRep R → IndCh (galEmb K M Ω) r R → IsAutC ι R
def UpQuadI : Prop :=
  ∀ (F E Ω : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field E] [NumberField E] [IsTotallyComplex E] [Field Ω] [Algebra F E]
    [Algebra F Ω] [Algebra E Ω] [IsScalarTower F E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ),
    Module.finrank F E = 2 → ∀ (r : G F Ω →* GL (Fin 2) (Qbar l)) (π : TR.CuspSub F 2), Continuous r → π.IsRegAlg → AttR ι r π →
      IsIrr (r.comp (galEmb F E Ω)) → ∃ P : CuspSub E 2, (CG.mk P).IsRegAlg ∧ AttC ι (r.comp (galEmb F E Ω)) P ∧
        ∀ (τ : E →+* ℂ) m, π.HasInfChar (InfinitePlace.mk (τ.comp (algebraMap F E))) m → P.HasInfChar τ m
def UpSolI : Prop :=
  ∀ (F E Ω : Type) [Field F] [NumberField F] [IsTotallyComplex F] [Field E] [NumberField E] [IsTotallyComplex E] [Field Ω] [Algebra F E]
    [Algebra F Ω] [Algebra E Ω] [IsScalarTower F E Ω] [IsAlgClosure E Ω] [IsGalois F E] [Group.IsSolvable (E ≃ₐ[F] E)] (l : ℕ) [Fact l.Prime]
    (ι : Qbar l ≃+* ℂ) (r : G F Ω →* GL (Fin 2) (Qbar l)) (π : CuspSub F 2), Continuous r → (CG.mk π).IsRegAlg → AttC ι r π →
      IsIrr (r.comp (galEmb F E Ω)) → ∃ P : CuspSub E 2, (CG.mk P).IsRegAlg ∧ AttC ι (r.comp (galEmb F E Ω)) P ∧
        ∀ (τ : E →+* ℂ) m, π.HasInfChar (τ.comp (algebraMap F E)) m → P.HasInfChar τ m
def AttInd : Prop :=
  ∀ (F E Ω : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Field Ω] [Algebra F E] [Algebra F Ω] [Algebra E Ω]
    [IsScalarTower F E Ω] [IsAlgClosure E Ω], Module.finrank F E = 2 → ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
    (r : G E Ω →* GL (Fin 2) (Qbar l)) (R : G F Ω →* GL (Fin 4) (Qbar l)) sat satP, (∀ w B B', sat w B → sat w B' → B = B') →
    (∀ w B B', satP w B → satP w B' → B = B') → AttachedSys ι r sat → IndSys (F := F) (E := E) sat satP → IsSSRep R →
    IndCh (galEmb F E Ω) r R → AttachedSys ι (tw R (cycBar F Ω l)⁻¹) satP
end UpperTheory.V.Z.Bc
end


