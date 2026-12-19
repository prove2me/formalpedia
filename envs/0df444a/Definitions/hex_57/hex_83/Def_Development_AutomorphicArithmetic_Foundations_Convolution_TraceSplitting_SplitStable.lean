-- Prove2me | Definitions.hex_57.hex_83.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_SplitStable
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_SplitStable
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T02:13:37.29783+00:00
-- url     : https://prove2.me/theorems/57836f22-aeb7-5af5-98d6-65bfdcd69223
-- title:
--   Split Stable
-- statement:
--   Definitions and structural lemmas for Split Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TraceSplitting/SplitStable.lean

import Definitions.hex_94.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_NormCharSplit
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_36.hex_08.Thm_Formalism_FG_InvIntVAux_Low_sum
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_sum
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_84.hex_56.Thm_Formalism_GM_GammaExpansion_IsPD_sum
import Theorems.hex_76.hex_c0.Thm_Formalism_GM_M_SSD_SFree_sum
import Theorems.hex_4e.hex_6a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_sum
import Theorems.hex_42.hex_7b.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_sum
import Theorems.hex_9c.hex_6c.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_sum
import Theorems.hex_15.hex_b5.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_conj
import Theorems.hex_86.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_sum
import Theorems.hex_68.hex_45.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_conj
import Theorems.hex_d2.hex_56.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_sum
import Theorems.hex_e3.hex_fc.Thm_Formalism_L2_Col_FunAt_sum
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_50.hex_94.Thm_Formalism_L2_Col_LinOn_sum
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_a1.hex_08.Thm_Formalism_L2_G_ServJoint_VGeq_sum
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_1b.hex_44.Thm_Formalism_L2_Ker_IntOff_sum
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_cc.hex_4b.Thm_Formalism_L2_Th1_F_EndoZ_T_sum
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_f5.hex_2e.Thm_Formalism_LT_CoeffP_Bd_sum
import Theorems.hex_ca.hex_3c.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_sum
import Theorems.hex_cd.hex_3c.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMult_sum
import Theorems.hex_5e.hex_f9.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_sum
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum
import Theorems.hex_ee.hex_84.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_sum
import Theorems.hex_06.hex_47.Thm_Formalism_MainNotions_LatticeVariant_IntIn_sum
import Theorems.hex_d1.hex_5a.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_sum
import Theorems.hex_62.hex_3d.Thm_Formalism_MainNotions_LemmaBAlt_HomD_sum
import Theorems.hex_ad.hex_bd.Thm_Formalism_MainNotions_PlaneGram_CostOK_sum
import Theorems.hex_93.hex_7e.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_sum
import Theorems.hex_44.hex_b7.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_sum
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_09.hex_dd.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_sum
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_4e.hex_32.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_CoefHom_sum
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_c7.hex_b3.Thm_GlobalTheory_ArcPts_IsFactor_sum
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_cd.hex_ed.Thm_GlobalTheory_ConstTan_IsJet_sum
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_8e.hex_68.Thm_GlobalTheory_EndCalc_Rep_cmp
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_f4.hex_c1.Thm_GlobalTheory_FrameCmp_Bas_cmp
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_d4.hex_0c.Thm_GlobalTheory_LastSteps_Good_sum
import Theorems.hex_d8.hex_1a.Thm_GlobalTheory_ModelSum_HasModel_sum
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_0d.hex_2b.Thm_GlobalTheory_ProdThetaConj_ConjPair_sum
import Theorems.hex_d8.hex_36.Thm_GlobalTheory_ProjVar_Var_HasVal_sum
import Theorems.hex_f6.hex_a6.Thm_GlobalTheory_Proof_SemisimpleRepresentationIntegralConjugate_Realised_sum
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_ThetaAlgebraic_Gen_sum
import Theorems.hex_96.hex_df.Thm_GlobalTheory_ThetaAlgebraic_Good_sum
import Theorems.hex_48.hex_28.Thm_GlobalTheory_ThetaConj_CjF_sum
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_c1.hex_5c.Thm_GlobalTheory_ThetaModelGroup_RegAt_sum
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_69.hex_85.Thm_GlobalTheory_TrueGeo_ExtConj_conj
import Theorems.hex_7b.hex_64.Thm_GlobalTheory_UT_CoefVal_HV_cmp
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_94.hex_49.Thm_GlobalTheory_ZH_FrameNorm_Reg_sum
import Theorems.hex_46.hex_40.Thm_GlobalTheory_ZH_PowSec_Reg_sum
import Theorems.hex_21.hex_bd.Thm_GlobalTheory_ZH_SecValue_ValM_sum
import Theorems.hex_0c.hex_63.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sum
import Theorems.hex_b9.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_id
import Theorems.hex_c1.hex_3f.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sum
import Theorems.hex_1f.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sum
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_0a.hex_f5.Thm_PI_TermsAtPtFiniteW_IntE_sum
import Theorems.hex_91.hex_05.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_sum
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr
import Theorems.hex_a0.hex_94.Thm_ReciprocityTheory_PGsh_Up_MulStable_sum
import Theorems.hex_5f.hex_32.Thm_UpperTheory_V_TR_CuspSub_HasSat_card
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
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
open MeasureTheory NumberField IsDedekindDomain Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.L1 Formalism.BasicNotions GlobalTheory.PRep GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
open Formalism.L2.Host UpperTheory.V.Published UpperTheory.CBC
open scoped Classical
open scoped ComplexConjugate
namespace UpperTheory.ConvolutionTheory.T
def AbsLast : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (v : Pl K) [MeasurableSpace (Gw n v)] [BorelSpace (Gw n v)]
    (m : Measure (Gw n v)) [m.IsHaarMeasure] (U : Subgroup (Gw n v)), CO U →
    ∀ (ι : Type) [Fintype ι] (τ : ι → SmIrr (Gw n v)) (a : ι → ℂ) (Z : ι → Multiset ℂ) (τ₀ : SmIrr (Gw n v)) (c : ℂ) (Z₀ : Multiset ℂ),
    c ≠ 0 → Z₀ ≠ 0 → 0 ∉ Z₀ → (∀ i, 0 ∉ Z i) → fixedVectors τ₀.ρ U ≠ ⊥ →
    (∀ (φ : Gw n v → ℂ) (s₀ : ℂ) (s : ι → ℂ), Test φ → (∀ u ∈ U, ∀ g, φ (u * g) = φ g ∧ φ (g * u) = φ g) →
      HasTrace m τ₀.ρ φ s₀ → (∀ i, HasTrace m (τ i).ρ φ (s i)) →
      ∀ᶠ j : ℕ in atTop, c * (Z₀.map (· ^ j)).sum * s₀ = ∑ i, a i * ((Z i).map (· ^ j)).sum * s i) →
    ∃ i, Nonempty ((τ i).ρ.Equiv τ₀.ρ)
def PullBack : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) (v : Pl F) (w : PlacesOver E v),
    Function.Surjective (completionMap v w.1) →
    ∀ [MeasurableSpace (Gw n v)] [BorelSpace (Gw n v)] [MeasurableSpace (Gw n w.1)] [BorelSpace (Gw n w.1)]
      (mF : Measure (Gw n v)) (mE : Measure (Gw n w.1)), mF.IsHaarMeasure → mE.IsHaarMeasure → ∀ τ' : SmIrr (Gw n w.1),
    ∃ (τ : SmIrr (Gw n v)) (r : ℂ), r ≠ 0 ∧ (∀ τ₁ : SmIrr (Gw n v), Nonempty (τ₁.ρ.Equiv τ.ρ) → LocIso w τ₁ τ') ∧
      (∀ (ψ : Gw n w.1 → ℂ) (s : ℂ), HasTrace mF τ.ρ (fun g => ψ (mapGL n (completionMap v w.1) g)) s → HasTrace mE τ'.ρ ψ (r * s)) ∧
      ∀ (J : Subgroup (Gw n w.1)) (U : Subgroup (Gw n v)), CO J → (∀ g, g ∈ U ↔ mapGL n (completionMap v w.1) g ∈ J) →
        CO U ∧ (fixedVectors τ'.ρ J ≠ ⊥ → fixedVectors τ.ρ U ≠ ⊥) ∧
        ∀ φ : Gw n v → ℂ, Test φ → (∀ u ∈ U, ∀ g, φ (u * g) = φ g ∧ φ (g * u) = φ g) →
          ∃ ψ : Gw n w.1 → ℂ, Test ψ ∧ (∀ u ∈ J, ∀ g, ψ (u * g) = ψ g ∧ ψ (g * u) = ψ g) ∧
            φ = fun g => ψ (mapGL n (completionMap v w.1) g)
def UnitTrace : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (V : Submodule ℂ (LL μ)),
    IsSummand μ V → ∀ (w : Pl K) [MeasurableSpace (Gw n w)] [BorelSpace (Gw n w)] (m : Measure (Gw n w)), m.IsHaarMeasure →
    ∀ (τ : SmIrr (Gw n w)) (J : Subgroup (Gw n w)), Occurs μ V w τ → CO J → V ⊓ fixL μ w J ≠ ⊥ →
      fixedVectors τ.ρ J ≠ ⊥ ∧ Test ((J : Set (Gw n w)).indicator (1 : Gw n w → ℂ)) ∧
      (∀ u ∈ J, ∀ g, (J : Set (Gw n w)).indicator (1 : Gw n w → ℂ) (u * g) = (J : Set (Gw n w)).indicator 1 g ∧
        (J : Set (Gw n w)).indicator (1 : Gw n w → ℂ) (g * u) = (J : Set (Gw n w)).indicator 1 g) ∧
      ∃ s : ℂ, s ≠ 0 ∧ HasTrace m τ.ρ ((J : Set (Gw n w)).indicator 1) s
def OneTerm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (n l : ℕ), 0 < n →
    ∀ (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (θ : Twist μ) (𝔰 : Side θ l) (V : Submodule ℂ (LL μ)) Λ t,
    IsSummand μ V → V.map (θ.U : LL μ →ₗ[ℂ] LL μ) = V → At μ 𝔰.S V Λ t → ∀ (x : ℝ) (j : ℕ),
      𝔰.tr (fun V' => At μ 𝔰.S V' Λ t) x j = trOn (eigIn V 𝔰.toAmp.A x) ((𝔰.Uq 0 ^ j) ∘L Rop μ 𝔰.g ∘L θ.U)
def SideSum : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyComplex F] (σ : E ≃ₐ[F] E)
    (n l : ℕ), 0 < n → ∀ (μ : Measure (normOneGL F n)) [μ.IsHaarMeasure] (ν : Measure (archGroup F n)) [ν.IsHaarMeasure]
    [∀ v : Pl F, MeasurableSpace (Gw n v)] [∀ v : Pl F, BorelSpace (Gw n v)] (m : ∀ v : Pl F, Measure (Gw n v)),
    (∀ v, (m v).IsHaarMeasure ∧ m v (GLnLocal.integralGL (v.adicCompletion F) n) = 1) →
    ∀ (a : TI F n) (q : Pl F) (w₀ : PlacesOver E q) (S : Finset (Pl F)) (UF : ∀ v : Pl F, Subgroup (Gw n v)) (e : Fin n → ℤ),
      Antitone e → ∀ (p : Submodule ℂ (LL μ) → Prop) (x : ℝ), 0 < x →
      ∃ (ι : Type) (_ : Fintype ι) (V : ι → Submodule ℂ (LL μ)) (τ : ι → ∀ v : Pl F, SmIrr (Gw n v)) (b : ι → ℂ) (Z : ι → Multiset ℂ),
        (∀ i, IsSummand μ (V i) ∧ p (V i) ∧ 0 ∉ Z i ∧ ∀ v, Occurs μ (V i) v (τ i v)) ∧
        ∀ (L : GM.Loc σ n q w₀) (𝔣 : Side (Twist.id μ) l), L.S = S → (∀ v ∈ S, L.UF v = UF v) → GM.IsSideF L ν a e 𝔣 →
          ∀ s : ι → Pl F → ℂ, (∀ i, ∀ v ∈ S, HasTrace (m v) (τ i v).ρ (L.f v) (s i v)) → ∀ j : ℕ,
            𝔣.tr p x j = ∑ i, b i * ((Z i).map (· ^ j)).sum * ∏ v ∈ S, s i v
def PickS : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsTotallyComplex F]
    [IsTotallyComplex E] (σ : E ≃ₐ[F] E), (∀ τ, τ ∈ Subgroup.zpowers σ) → (Module.finrank F E).Prime → ∀ n : ℕ, 0 < n →
    ∀ (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure] (V : Submodule ℂ (LL μ)) Λ t, IsSummand μ V → AtAE μ V Λ t → ∀ v : Pl F,
      ∃ (S : Finset (Pl F)) (q : Pl F) (_ : PlacesOver E q), v ∈ S ∧ q ∉ S ∧ GM.Split E q ∧ (∀ u ∉ S, GM.Unr E u) ∧
        (∀ w : Pl E, w.under (𝓞 F) ∉ S → V ⊓ fixL μ w (GLnLocal.integralGL (w.adicCompletion E) n) ≠ ⊥) ∧
        ∀ S' : Set (Pl E), (∀ w, w ∈ S' ↔ w.under (𝓞 F) ∈ S ∨ w.under (𝓞 F) = q) →
          At μ S' V Λ t ∧ (∀ τ, (Λ τ).card = n) ∧ ∀ w ∉ S', (t w).card = n ∧ 0 ∉ t w
def PickInf : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsTotallyComplex F]
    [IsTotallyComplex E] (σ : E ≃ₐ[F] E), (∀ τ, τ ∈ Subgroup.zpowers σ) → (Module.finrank F E).Prime → ∀ n : ℕ, 0 < n →
    ∀ (μE : Measure (normOneGL E n)) [μE.IsHaarMeasure] (μF : Measure (normOneGL F n)) [μF.IsHaarMeasure] (u : LL μE), u ≠ 0 →
      ∃ (m : ℕ) (_ : Module.finrank F E = m + 1) (D : InfD σ m) (s : Fin (m + 1) → archGroup F n →* archGroup E n)
        (hs : ∀ i, Continuous (s i)) (νE : Measure (archGroup E n)) (_ : νE.IsHaarMeasure) (νF : Measure (archGroup F n))
        (_ : νF.IsHaarMeasure) (b a : TI F n) (aE : TI E n) (aF : TI F n), IsBlockElement D n s ∧ ArchSlot D νE νF b a aE aF ∧
        GM.AmpFn μE νE aE ∧ GM.AmpFn μF νF aF ∧ GM.ArchPair σ νE νF aE aF 1 ∧ OComponent μE (s 0) (hs 0) νF a u ≠ 0
def SplitLev : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsTotallyComplex F]
    [IsTotallyComplex E] (σ : E ≃ₐ[F] E), (∀ τ, τ ∈ Subgroup.zpowers σ) → (Module.finrank F E).Prime → ∀ n : ℕ, 0 < n →
    ∀ (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure] (V : Submodule ℂ (LL μ)), IsSummand μ V → ∀ v : Pl F, GM.Split E v →
      ∃ (U : Subgroup (Gw n v)) (J : ∀ u : PlacesOver E v, Subgroup (Gw n u.1)), CO U ∧
        U ≤ GLnLocal.integralGL (v.adicCompletion F) n ∧
        ∀ u, CO (J u) ∧ (∀ g, g ∈ U ↔ mapGL n (completionMap v u.1) g ∈ J u) ∧ V ⊓ fixL μ u.1 (J u) ≠ ⊥
def SplitStable : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsTotallyComplex F]
    [IsTotallyComplex E] (σ : E ≃ₐ[F] E), (∀ τ, τ ∈ Subgroup.zpowers σ) → (Module.finrank F E).Prime → ∀ n : ℕ, 0 < n →
    ∀ v : Pl F, GM.Split E v → ∀ (U : Subgroup (Gw n v)) (J : ∀ u : PlacesOver E v, Subgroup (Gw n u.1)),
      (∀ u g, g ∈ U ↔ mapGL n (completionMap v u.1) g ∈ J u) →
      (∀ x : GL (Fin n) (CompletionsOver E v), (∀ u, GM.cmp u x ∈ J u) → ∀ u, GM.cmp u (mapGL n (galFin σ v) x) ∈ J u) ∧
      (CO U → U ≤ GLnLocal.integralGL (v.adicCompletion F) n →
        ∃ UE : Subgroup (GL (Fin n) (CompletionsOver E v)), (∀ g, g ∈ UE ↔ ∀ u, GM.cmp u g ∈ J u) ∧
          IsOpen (UE : Set (GL (Fin n) (CompletionsOver E v))) ∧ (UE : Set (GL (Fin n) (CompletionsOver E v))) ⊆ unitSet E n v)
def SplitMatch : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsTotallyComplex F]
    [IsTotallyComplex E] (σ : E ≃ₐ[F] E), (∀ τ, τ ∈ Subgroup.zpowers σ) → (Module.finrank F E).Prime → ∀ n : ℕ, 0 < n →
    ∀ (v : Pl F) (w : PlacesOver E v), GM.Split E v → ∀ (U : Subgroup (Gw n v)) (J : ∀ u : PlacesOver E v, Subgroup (Gw n u.1)),
      CO U → (∀ u, CO (J u) ∧ ∀ g, g ∈ U ↔ mapGL n (completionMap v u.1) g ∈ J u) →
      ∃ c : ℂ, ∀ ψ : Gw n w.1 → ℂ, Test ψ → (∀ u ∈ J w, ∀ g, ψ (u * g) = ψ g ∧ ψ (g * u) = ψ g) →
        GM.MatchAt σ v c
          (GM.prodFn (Function.update (fun u : PlacesOver E v => ((J u : Set (Gw n u.1)).indicator 1 : Gw n u.1 → ℂ)) w ψ))
          (fun g => ψ (mapGL n (completionMap v w.1) g)) ∧
        Test (GM.prodFn (Function.update (fun u : PlacesOver E v => ((J u : Set (Gw n u.1)).indicator 1 : Gw n u.1 → ℂ)) w ψ)) ∧
        Test (fun g => ψ (mapGL n (completionMap v w.1) g)) ∧
        (∀ y : GL (Fin n) (CompletionsOver E v), (∀ u, GM.cmp u y ∈ J u) → ∀ g,
          GM.prodFn (Function.update (fun u : PlacesOver E v => ((J u : Set (Gw n u.1)).indicator 1 : Gw n u.1 → ℂ)) w ψ) (y * g) =
          GM.prodFn (Function.update (fun u : PlacesOver E v => ((J u : Set (Gw n u.1)).indicator 1 : Gw n u.1 → ℂ)) w ψ) g) ∧
        ∀ y ∈ U, ∀ g, ψ (mapGL n (completionMap v w.1) (y * g)) = ψ (mapGL n (completionMap v w.1) g)
def InertData : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsTotallyComplex F]
    [IsTotallyComplex E] (σ : E ≃ₐ[F] E), (∀ τ, τ ∈ Subgroup.zpowers σ) → (Module.finrank F E).Prime → ∀ n : ℕ, 0 < n →
    ∀ (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure] (V : Submodule ℂ (LL μ)), IsSummand μ V → ∀ v : Pl F, ¬ GM.Split E v →
      ∃ (J : ∀ u : PlacesOver E v, Subgroup (Gw n u.1)) (χ : ∀ u : PlacesOver E v, Gw n u.1 → ℂ) (f : Gw n v → ℂ)
        (UE : Subgroup (GL (Fin n) (CompletionsOver E v))) (UF : Subgroup (Gw n v)),
        (∀ u, CO (J u) ∧ IsChr (J u) (χ u) ∧ RankOne μ V u.1 (J u) (χ u) ∧ V ⊓ eigL μ u.1 (J u) (χ u) ≠ ⊥) ∧
        (∀ x : GL (Fin n) (CompletionsOver E v), (∀ u, GM.cmp u x ∈ J u) → (∀ u, GM.cmp u (mapGL n (galFin σ v) x) ∈ J u) ∧
          ∏ᶠ u : PlacesOver E v, χ u (GM.cmp u (mapGL n (galFin σ v) x)) = ∏ᶠ u : PlacesOver E v, χ u (GM.cmp u x)) ∧
        GM.MatchAt σ v 1 (GM.prodFn fun u : PlacesOver E v => (J u : Set (Gw n u.1)).indicator fun x => conj (χ u x)) f ∧
        Test (GM.prodFn fun u : PlacesOver E v => (J u : Set (Gw n u.1)).indicator fun x => conj (χ u x)) ∧ Test f ∧
        IsOpen (UE : Set (GL (Fin n) (CompletionsOver E v))) ∧ (UE : Set (GL (Fin n) (CompletionsOver E v))) ⊆ unitSet E n v ∧
        IsOpen (UF : Set (Gw n v)) ∧ UF ≤ GLnLocal.integralGL (v.adicCompletion F) n ∧
        (∀ y ∈ UE, ∀ g, (GM.prodFn fun u : PlacesOver E v => (J u : Set (Gw n u.1)).indicator fun x => conj (χ u x)) (y * g) =
          (GM.prodFn fun u : PlacesOver E v => (J u : Set (Gw n u.1)).indicator fun x => conj (χ u x)) g) ∧
        ∀ y ∈ UF, ∀ g, f (y * g) = f g
def OffStable : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsTotallyComplex F]
    [IsTotallyComplex E] (σ : E ≃ₐ[F] E), (∀ τ, τ ∈ Subgroup.zpowers σ) → (Module.finrank F E).Prime → ∀ n : ℕ, 0 < n →
    ∀ v : Pl F, (∀ x : GL (Fin n) (CompletionsOver E v), (∀ u, GM.cmp u x ∈ GLnLocal.integralGL (u.1.adicCompletion E) n) →
        ∀ u, GM.cmp u (mapGL n (galFin σ v) x) ∈ GLnLocal.integralGL (u.1.adicCompletion E) n) ∧
      (∀ x : GL (Fin n) (CompletionsOver E v), (∀ u, GM.cmp u x ∈ GLnLocal.iwahori (u.1.adicCompletion E) n) →
        ∀ u, GM.cmp u (mapGL n (galFin σ v) x) ∈ GLnLocal.iwahori (u.1.adicCompletion E) n) ∧
      (∃ U : Subgroup (GL (Fin n) (CompletionsOver E v)), (U : Set (GL (Fin n) (CompletionsOver E v))) = unitSet E n v) ∧
      (∃ U : Subgroup (GL (Fin n) (CompletionsOver E v)), ∀ g, g ∈ U ↔ ∀ u, GM.cmp u g ∈ GLnLocal.iwahori (u.1.adicCompletion E) n) ∧
      ∀ w : Pl E, CO (GLnLocal.integralGL (w.adicCompletion E) n) ∧ CO (GLnLocal.iwahori (w.adicCompletion E) n) ∧
        GLnLocal.iwahori (w.adicCompletion E) n ≤ GLnLocal.integralGL (w.adicCompletion E) n
end UpperTheory.ConvolutionTheory.T


