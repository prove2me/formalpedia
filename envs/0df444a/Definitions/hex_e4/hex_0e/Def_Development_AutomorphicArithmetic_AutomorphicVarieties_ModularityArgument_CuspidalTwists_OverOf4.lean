-- Prove2me | Definitions.hex_e4.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_OverOf4
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_OverOf4
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T03:34:51.704453+00:00
-- url     : https://prove2.me/theorems/e40e278c-4c7d-5da5-9e43-91773c932fe0
-- title:
--   Over Of4
-- statement:
--   Definitions and structural lemmas for Over Of4, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/OverOf4.lean

import Definitions.hex_5a.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PromodularityCaseThree
import Definitions.hex_70.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_AutomorphyRankFourPolarizedAlt
import Theorems.hex_f3.hex_5e.Thm_Formalism_FourierDecayAlt_P_A6x7_admitted_quad
import Theorems.hex_8a.hex_06.Thm_Formalism_FourierDecayAlt_P_A6x7_big
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c5.hex_64.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_quad
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_61.hex_96.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_quad
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_a8.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M2
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_7c.hex_3f.Thm_Formalism_L2_Col_WmSchw_insert
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_d0.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_Arith_Lev_DGamLcm_ok
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_95.hex_32.Thm_Formalism_L2_Pj_Par_F_le
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_64.hex_61.Thm_Formalism_MainNotions_OnePlaceEstimates_GapAndSizeRange_toC
import Theorems.hex_1c.hex_53.Thm_Formalism_MainNotions_PrimeDegreeVariant_FamilyFreeObjectInputs_toB
import Theorems.hex_a9.hex_18.Thm_Formalism_MainNotions_S_TieN_JtOrbOKN_ok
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
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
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
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_f8.hex_c4.Thm_GlobalTheory_MatchTerm_Cl_cong
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_83.hex_a2.Thm_GlobalTheory_MemLoc_TAct_cong
import Theorems.hex_40.hex_9b.Thm_GlobalTheory_Mem_R3_GoodSet_irr
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_ff.hex_01.Thm_GlobalTheory_QuadDeriv_quad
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
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_f1.hex_a7.Thm_GlobalTheory_ZH_ClosLift_big
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_6c.hex_98.Thm_GlobalTheory_ZH_TestMap_big
import Theorems.hex_27.hex_d3.Thm_GlobalTheory_ZH_TorsCrd_big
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
import Theorems.hex_1e.hex_65.Thm_PI_PinHostLoc_UnitaryGroupMassFormula_irr
import Theorems.hex_af.hex_ac.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_cong
import Theorems.hex_64.hex_f3.Thm_PI_UnitaryGroupMassFormula_LSC_DeterminantMonotonicity_quad
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_42.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_irr
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut
import Theorems.hex_38.hex_63.Thm_UpperTheory_V_Cu_AutomorphyRankFour_s
import Theorems.hex_70.hex_9a.Thm_UpperTheory_V_Z_Bc_IndWeakQ_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N IsLocalRing Polynomial
open UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S3
open scoped Matrix
namespace UpperTheory.V.Cu
structure Dat (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] where
  ι : Qbar l ≃+* ℂ
  c : Coef l
  D : Raw Ω c
  T₀ : Tower D
  ctx : Ctx3 D
  ok : T₀.Ok
  K' : IntermediateField ℚ Ω
  [nK : NumberField K']
  quad : QuadOn T₀ K'
  k : ℕ
  m : ℕ
  big : 2 * m + 3 ≤ k
  cong : k - 1 ≡ D.e [MOD l - 1]
  δ : G ℚ Ω →* c.Oˣ
  tw : Tw4 T₀ k δ
  θ : G ℚ Ω →* (Qbar l)ˣ
  ρ : G ℚ Ω →* GL (Fin 2) (Qbar l)
  eis : EisRep ι (toB (phi D T₀.pr)) θ k ρ
  irr : IrrOpen ρ
  c₁ : Coef l
  h : c.O ≤ c₁.O
  ρ₁ : G ℚ Ω →* M2 c₁.O
  x : ValuationSubring Ω → c₁.O
  mod : Mod4 D T₀.pr θ k (resQ T₀.F T₀.g0) ρ h ρ₁ x
  τ : G ℚ Ω →* M2 c₁.O
  s : ValuationSubring Ω → c₁.O
  κ : G K' Ω →* (Qbar l)ˣ
  tau : TauDat ι K' (resQ T₀.F T₀.g0) m c₁ τ s κ
  aut : AutOffS ι K' ρ (tenB ρ₁ τ)
  w : ℕ
  wp : w.Prime
  wsp : T₀.Splits w
  wunr : ∀ A, Raw.Away {w} A → Ine (F := ℚ) A ≤ θ.ker
attribute [instance] Dat.nK
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime]
def Dat.Q (d : Dat Ω l) (T : Tower d.D) : PD T.ι (G T.F Ω) d.c₁.O :=
  ⟨(rep4 (toC d.h d.δ) d.ρ₁ d.τ).comp (resQ T.F), fun v => flg (d.x (T.pl v)) (d.s (T.pl v))⟩
def RhoEx : Prop :=
  PropEG → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (c : Coef l) (D : Raw Ω c) (T₀ : Tower D),
    Ctx3 D → T₀.Ok → Four T₀ → ∀ (ι : Qbar l ≃+* ℂ) (B : ℕ) (c₀ : Coef l),
    ∃ (w : ℕ) (θ : G ℚ Ω →* (Qbar l)ˣ) (k : ℕ) (ρ : G ℚ Ω →* GL (Fin 2) (Qbar l)) (c₁ : Coef l) (h : c.O ≤ c₁.O)
      (ρ₁ : G ℚ Ω →* M2 c₁.O) (x : ValuationSubring Ω → c₁.O), w.Prime ∧ T₀.Splits w ∧ θ ^ l = 1 ∧ KillsMu w θ ∧ B ≤ k ∧
      k - 1 ≡ D.e [MOD l - 1] ∧ EisRep ι (toB (phi D T₀.pr)) θ k ρ ∧ IrrOpen ρ ∧ c₀.O ≤ c₁.O ∧
      Mod4 D T₀.pr θ k (resQ T₀.F T₀.g0) ρ h ρ₁ x
def TwEx4 : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (c : Coef l) (D : Raw Ω c) (T₀ : Tower D), Ctx3 D →
    ∀ k : ℕ, 1 ≤ k → k - 1 ≡ D.e [MOD l - 1] → ∃ δ, Tw4 T₀ k δ
def PairOf4 : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (d : Dat Ω l) (T : Tower d.D), d.T₀.Le T → T.Ok → ∀ (W : Finset ℕ) (R : Type) [CommRing R] (f : d.c₁.O →+* R),
    (∀ g ∈ T.F.fixingSubgroup, f (d.ρ₁ g).det = f (inc d.h (Phi d.D d.T₀.pr d.k g))) →
    (∀ A, Raw.Away (insert l W) A → ∀ g ∈ Ine (F := T.F) A, d.θ (resQ T.F g) = 1) →
    (T.fr W).IsPair (f.comp (inc d.h)) ((d.Q T).map f)
def ResOf4 : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (d : Dat Ω l) (T : Tower d.D), d.T₀.Le T → ∀ (W : Finset ℕ) (R : Type) [Field R] (f : d.c₁.O →+* R), (∀ y ∈ maximalIdeal d.c₁.O, f y = 0) →
    (T.fr W).Res (f.comp (inc d.h)) ((d.Q T).map f) ∧ Supp nM ((d.Q T).map f).r ∧ InA ((d.Q T).map f) ∧
      ∀ g, f (d.ρ₁ g).det = f (inc d.h (Phi d.D d.T₀.pr d.k g))
def ContOf4 : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (d : Dat Ω l) (T : Tower d.D), (d.Q T).Cont (maximalIdeal d.c₁.O) ∧
    ∀ (R : Type) [CommRing R] (f : d.c₁.O →+* R), (∀ y ∈ maximalIdeal d.c₁.O, f y = 0) → ((d.Q T).map f).Cont ⊥
def EntOf4 : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (d : Dat Ω l) (T : Tower d.D), d.T₀.Le T → T.Ok → ∀ (R : Type) [Field R] (f : d.c₁.O →+* R), (∀ y ∈ maximalIdeal d.c₁.O, f y = 0) →
    Ent ((d.Q T).map f).r (-wBe) ∧ Ent ((d.Q T).map f).r (-wTh)
def OverOf4 : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (d : Dat Ω l) (T : Tower d.D) (hT : d.T₀.Le T) (R : Type) [Field R] (f : d.c₁.O →+* R), (∀ y ∈ maximalIdeal d.c₁.O, f y = 0) →
    d.T₀.OverT hT ((d.Q d.T₀).map f) ((d.Q T).map f)
def WtsOf4 : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (d : Dat Ω l) (T : Tower d.D) (U : Subgroup (G ℚ Ω)) (j : ℤ), IsOpen (U : Set (G ℚ Ω)) → (∀ g ∈ U, d.δ g ^ 2 = chiO ℚ Ω l d.c.O g ^ j) →
    T.Wts (fun i => j + 2 * ![(d.k : ℤ) - 1 + d.m, (d.k : ℤ) - 1 - d.m, d.m, -(d.m : ℤ)] i)
      ((d.Q T).map (algebraMap d.c₁.O (PadicAlgCl l)))
def AlNe : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (d : Dat Ω l) (T : Tower d.D), d.T₀.Le T → T.Ok → ∃ g ∈ T.G', resQ T.F g ∉ d.K'.fixingSubgroup
def IrrOf4 : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (d : Dat Ω l) (T : Tower d.D), d.T₀.Le T → T.Ok → Irr (((d.Q T).map (algebraMap d.c₁.O (PadicAlgCl l))).r.comp T.G'.subtype)
def AutOf4 : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (d : Dat Ω l) (T : Tower d.D), d.T₀.Le T → T.Ok →
    Irr (((d.Q T).map (algebraMap d.c₁.O (PadicAlgCl l))).r.comp T.G'.subtype) →
    ∃ π : CuspSub T.L 4, (CG.mk π).IsRegAlg ∧ AttC d.ι (Af.tw (((d.Q T).map (algebraMap d.c₁.O (PadicAlgCl l))).r.comp
      (resLe T.F_le)).toHomUnits ((toB d.δ).comp (resQ T.L))⁻¹) π
def SeedOf4 : Prop :=
  WtsOf4 → IrrOf4 → AutOf4 → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (d : Dat Ω l) (T : Tower d.D), d.T₀.Le T → T.Ok →
    T.IsSeed d.ι ((d.Q T).map (algebraMap d.c₁.O (PadicAlgCl l)))
end UpperTheory.V.Cu
end


