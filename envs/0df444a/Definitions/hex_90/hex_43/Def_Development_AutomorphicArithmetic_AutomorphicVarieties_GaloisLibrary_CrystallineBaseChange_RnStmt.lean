-- Prove2me | Definitions.hex_90.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_RnStmt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_RnStmt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T16:13:32.360317+00:00
-- url     : https://prove2.me/theorems/9043b5ab-7736-5fe0-b5e6-070c7e225f1f
-- title:
--   Rn Stmt
-- statement:
--   Definitions and structural lemmas for Rn Stmt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CrystallineBaseChange/RnStmt.lean

import Definitions.hex_9e.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_HfStmt
import Definitions.hex_32.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_CuspCritAlt
import Definitions.hex_9a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_HasPairingOfHerm
import Definitions.hex_be.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_RepNewform
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_51.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_one
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_f6.hex_00.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_coef
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_22.hex_25.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_coef
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one
import Theorems.hex_fa.hex_9e.Thm_Formalism_G0_AllButLESmithP_down
import Theorems.hex_7f.hex_38.Thm_Formalism_GM_M_SSD_Good_one
import Theorems.hex_22.hex_2b.Thm_Formalism_GM_M_SSD_Good_prod
import Theorems.hex_99.hex_fb.Thm_Formalism_GM_M_SSD_SFree_prod
import Theorems.hex_4b.hex_cf.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_one
import Theorems.hex_b7.hex_4a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_prod
import Theorems.hex_52.hex_35.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_one
import Theorems.hex_b9.hex_7f.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_prod
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_a8.hex_6f.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_one
import Theorems.hex_ff.hex_19.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_one
import Theorems.hex_5d.hex_b5.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_prod
import Theorems.hex_ab.hex_b3.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_down
import Theorems.hex_ba.hex_e7.Thm_Formalism_L2_Col_KernelArgumentHypothesisScalar_prod
import Theorems.hex_45.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_one
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_ad.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_down
import Theorems.hex_68.hex_0d.Thm_Formalism_L2_Ker_IntOff_one
import Theorems.hex_3e.hex_5c.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_prod
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_af.hex_9e.Thm_Formalism_LT_CoeffP_Bd_one
import Theorems.hex_68.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_LocGen_one
import Theorems.hex_b5.hex_b9.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_one
import Theorems.hex_43.hex_07.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_prod
import Theorems.hex_dd.hex_b2.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_one
import Theorems.hex_a7.hex_10.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_prod
import Theorems.hex_8c.hex_6b.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_one
import Theorems.hex_8b.hex_d7.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMono_one
import Theorems.hex_28.hex_36.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMono_prod
import Theorems.hex_3e.hex_7b.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_one
import Theorems.hex_78.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_prod
import Theorems.hex_64.hex_c8.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_prod
import Theorems.hex_3c.hex_75.Thm_Formalism_MainNotions_ExistsIdealDenominator_Per_prod
import Theorems.hex_74.hex_38.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_one
import Theorems.hex_ec.hex_bc.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_WeilData_scalar
import Theorems.hex_d9.hex_46.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_one
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_68.hex_a6.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_low
import Theorems.hex_0b.hex_b9.Thm_Formalism_MainNotions_LemmaBAlt_HomD_one
import Theorems.hex_62.hex_08.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_one
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_f9.hex_a7.Thm_Formalism_MainNotions_N_KillingConditions_WildPf_IsWild_one
import Theorems.hex_83.hex_d4.Thm_Formalism_MainNotions_PlaneGram_CostOK_prod
import Theorems.hex_d5.hex_77.Thm_Formalism_MainNotions_PlaneGram_Slope_one
import Theorems.hex_30.hex_2c.Thm_Formalism_MainNotions_PlaneGram_Slope_prod
import Theorems.hex_ac.hex_7e.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_one
import Theorems.hex_a2.hex_0e.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_prod
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_b2.hex_9c.Thm_Formalism_MainNotions_TwGoodAll_one
import Theorems.hex_89.hex_fe.Thm_Formalism_MainNotions_UnusedSlot33_PolarisationData_im_pos
import Theorems.hex_ce.hex_b3.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_CoefHom_one
import Theorems.hex_a9.hex_3b.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_CoefHom_prod
import Theorems.hex_b3.hex_40.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_one
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_53.hex_37.Thm_GlobalTheory_AffineThickening_Lifts_one
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a1.hex_12.Thm_GlobalTheory_EndCalc_Rep_one
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_c2.hex_b8.Thm_GlobalTheory_FlagBundle_Par_one
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_e1.hex_7d.Thm_GlobalTheory_FrameCmp_Rel_one
import Theorems.hex_26.hex_6d.Thm_GlobalTheory_GenericIso_GenericRel_one
import Theorems.hex_6e.hex_e7.Thm_GlobalTheory_GroupGlue_MulCompat_one
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_2c.hex_25.Thm_GlobalTheory_HermFrame_IsHermFrame_one
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_a3.hex_ef.Thm_GlobalTheory_IsBicharacter_one
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_80.hex_1c.Thm_GlobalTheory_LamTie_TeichTriv_one
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_2e.hex_9d.Thm_GlobalTheory_MatchTerm_Cl_down
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_63.hex_88.Thm_GlobalTheory_RelExp_HolAt_one
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_06.hex_70.Thm_GlobalTheory_Specialise_Specializes_one
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ee.hex_b2.Thm_GlobalTheory_SymLin_Rep_down
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down
import Theorems.hex_3c.hex_b8.Thm_GlobalTheory_TateTop_Gen_twist
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_c2.hex_e2.Thm_GlobalTheory_TorsionGenerators_IsGenSystem_down
import Theorems.hex_c5.hex_10.Thm_GlobalTheory_UT_CoefField_HE_one
import Theorems.hex_77.hex_af.Thm_GlobalTheory_UT_CoefVal_HV_one
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_UT_PhiOrder_Rep_one
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_2f.hex_b8.Thm_GlobalTheory_VecInv_Stab_one
import Theorems.hex_cd.hex_c9.Thm_GlobalTheory_Vert_FiniteLenTwists_twist
import Theorems.hex_55.hex_32.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_one_cee0c40bd8b2
import Theorems.hex_5e.hex_ab.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_prod_eef26cbcc0b2
import Theorems.hex_7e.hex_08.Thm_P2M_Formalism_MainNotions_BridgeLemma__frPos_one_6713af968f81
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_f4.hex_c9.Thm_PI_QmIndepW_scalar
import Theorems.hex_c5.hex_d6.Thm_PI_TCS_coef
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod
import Theorems.hex_4a.hex_68.Thm_UpperTheory_V_TR_CuspSub_HasSat_twist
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
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual Polynomial MeasureTheory
open GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Nf UpperTheory.V.Sd CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups ModularForm Manifold
namespace UpperTheory.V.Br
structure IsLow (k : ℕ) (φ : TR.Sm ℚ 2) : Prop where
  wt : ∀ v, TR.Eop v 0 1 φ - TR.Eop v 1 0 φ = (Complex.I * k) • φ
  low : ∀ v, TR.Eop v 0 0 φ - TR.Eop v 1 1 φ = Complex.I • (TR.Eop v 0 1 φ + TR.Eop v 1 0 φ)
  one : ∀ v, TR.Eop v 0 0 φ + TR.Eop v 1 1 φ = 0
def CapTwo : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (π : TR.CuspSub F 2) (v : InfinitePlace F) (a b : ℂ), π.HasInfChar v {a, b} →
    ∀ φ ∈ π.V, TR.Eop v 0 0 φ + TR.Eop v 1 1 φ = (a + b) • φ ∧
      TR.Eop v 0 0 (TR.Eop v 0 0 φ) + TR.Eop v 0 1 (TR.Eop v 1 0 φ) + TR.Eop v 1 0 (TR.Eop v 0 1 φ) + TR.Eop v 1 1 (TR.Eop v 1 1 φ) =
        (a ^ 2 + b ^ 2 - 1 / 2) • φ
def WtVec : Prop :=
  ∀ π : TR.CuspSub ℚ 2, ∃ φ ∈ π.V, φ ≠ 0 ∧ ∃ n : ℤ, ∀ v, TR.Eop v 0 1 φ - TR.Eop v 1 0 φ = (Complex.I * n) • φ
def Sl2Low : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (W R L : Module.End ℂ V) (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (k : ℕ), 3 ≤ k →
    W * R - R * W = (2 : ℂ) • R → W * L - L * W = (-2 : ℂ) • L → (4 : ℂ) • (R * L) = ((k : ℂ) * (k - 2)) • 1 - (W * W - (2 : ℂ) • W) →
    (4 : ℂ) • (L * R) = ((k : ℂ) * (k - 2)) • 1 - (W * W + (2 : ℂ) • W) →
    (∀ x, H x x = 0 → x = 0) → (∀ x y, H (W x) y = H x (W y)) → (∀ x y, H (R x) y = -H x (L y)) → (∀ x y, H (L x) y = -H x (R y)) →
    (∃ x, x ≠ 0 ∧ ∃ n : ℤ, W x = (n : ℂ) • x) →
    ∃ x, x ≠ 0 ∧ ((W x = (k : ℂ) • x ∧ L x = 0) ∨ (W x = (-(k : ℂ)) • x ∧ R x = 0))
def HolVec : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ π : TR.CuspSub ℚ 2, (∀ v, π.HasInfChar v {((k : ℂ) - 1) / 2, -(((k : ℂ) - 1) / 2)}) →
    ∀ H, Gk.IsHerm π H → ∃ φ ∈ π.V, φ ≠ 0 ∧ IsLow k φ
def LevelVec : Prop :=
  ∀ (k : ℕ) (π : TR.CuspSub ℚ 2), (∃ φ ∈ π.V, φ ≠ 0 ∧ IsLow k φ) →
    ∃ (N : ℕ) (ψ : DirichletCharacter ℂ N) (ν : HChar ℚ), 1 ≤ N ∧ IsDirOf ψ ν ∧
      ∃ φ ∈ (π.twist ν).V, φ ≠ 0 ∧ IsLow k φ ∧ ∀ u ∈ K1G N, TR.finRep ℚ 2 u φ = φ
def CharOf : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ (ω : HChar ℚ) (φ : TR.Sm ℚ 2), φ ≠ 0 → (∀ v, TR.Eop v 0 0 φ + TR.Eop v 1 1 φ = 0) →
    (∀ u ∈ K1G N, TR.finRep ℚ 2 u φ = φ) →
    (∀ (z : Ideles ℚ) (g : GA ℚ 2), φ.1 (Matrix.GeneralLinearGroup.scalar (Fin 2) z * g) = ((ω.1 z : ℂˣ) : ℂ) * φ.1 g) →
    ∃ χ : DirichletCharacter ℂ N, IsDirOf χ ω
def down (k : ℕ) (φ : GA ℚ 2 → ℂ) (z : ℍ) : ℂ :=
  ((z.im ^ (-((k : ℝ) / 2)) : ℝ) : ℂ) * φ (upR (aff (Units.mk0 z.im z.im_pos.ne') z.re))
def DownLift : Prop :=
  ∀ (k N : ℕ), 1 ≤ N → ∀ φ : TR.Sm ℚ 2, (∀ γ g, φ.1 (ratGL ℚ 2 γ * g) = φ.1 g) → IsLow k φ → (∀ u ∈ K1G N, TR.finRep ℚ 2 u φ = φ) →
    Nf.IsLift k N (down k φ.1) φ.1
def DownHol : Prop := ∀ (k : ℕ) (φ : TR.Sm ℚ 2), IsLow k φ → MDiff (down k φ.1)
def DownChar : Prop :=
  ∀ (k N : ℕ), 1 ≤ N → ∀ (χ : DirichletCharacter ℂ N) (ω : HChar ℚ), IsDirOf χ ω → ∀ (f : ℍ → ℂ) (φ : GA ℚ 2 → ℂ), Nf.IsLift k N f φ →
    (∀ (z : Ideles ℚ) (g : GA ℚ 2), φ (Matrix.GeneralLinearGroup.scalar (Fin 2) z * g) = ((ω.1 z : ℂˣ) : ℂ) * φ g) → HasChar k χ f
def PerZero : Prop :=
  ∀ (f : ℍ → ℂ) (N : ℕ), 0 < N → MDiff f → (∀ z : ℍ, f ((N : ℝ) +ᵥ z) = f z) →
    (∃ (C : ℝ) (m : ℕ), ∀ z : ℍ, 1 ≤ z.im → |z.re| ≤ N → ‖f z‖ ≤ C * z.im ^ m) →
    (∀ z : ℍ, ∫ t in (0 : ℝ)..N, f (t +ᵥ z) = 0) → IsZeroAtImInfty f
def CuspMean : Prop :=
  ∀ φ : TR.Sm ℚ 2, TR.IsCuspForm φ → ∀ g, ∃ N : ℕ, 0 < N ∧ ∀ y : GL (Fin 2) ℝ,
    Function.Periodic (fun t : ℝ => φ.1 (upR (aff 1 t) * (g * upR y))) N ∧ ∫ t in (0 : ℝ)..N, φ.1 (upR (aff 1 t) * (g * upR y)) = 0
def DownZero : Prop := ∀ (k : ℕ) (φ : TR.Sm ℚ 2), TR.IsCuspForm φ → IsLow k φ → IsZeroAtImInfty (down k φ.1)
def Deadel : Prop :=
  ∀ (k N : ℕ), 1 ≤ N → ∀ (χ : DirichletCharacter ℂ N) (ω : HChar ℚ), IsDirOf χ ω → ∀ φ : TR.Sm ℚ 2, TR.IsCuspForm φ → IsLow k φ →
    (∀ u ∈ K1G N, TR.finRep ℚ 2 u φ = φ) →
    (∀ (z : Ideles ℚ) (g : GA ℚ 2), φ.1 (Matrix.GeneralLinearGroup.scalar (Fin 2) z * g) = ((ω.1 z : ℂˣ) : ℂ) * φ.1 g) →
    ∃ f : CuspForm (Gamma1 N) (k : ℤ), HasChar k χ f ∧ Nf.IsLift k N f φ.1
def UOfSat : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (V : Type) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin 2) (w.adicCompletion F)) V) (x : V) (α β : ℂˣ), GlobalTheory.LFun.IsSatVecGL w ρ x {α, β} →
    Uop w ρ 0 x = ((((normV w : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * ((α : ℂ) + β)) • x ∧
    ρ (Matrix.GeneralLinearGroup.scalar (Fin 2) (atFin w (unif w))) x = ((α * β : ℂˣ) : ℂ) • x
def EigOf : Prop :=
  ∀ (k N : ℕ), 1 ≤ k → 1 ≤ N → ∀ (χ : DirichletCharacter ℂ N) (ω : HChar ℚ), IsDirOf χ ω → ∀ (f : CuspForm (Gamma1 N) (k : ℤ))
    (φ : TR.Sm ℚ 2), Nf.IsLift k N f φ.1 → IsHol k (lev N) ω φ → ∀ (w : Pl ℚ) (α β : ℂˣ), ¬ normV w ∣ N →
    GlobalTheory.LFun.IsSatVecGL w (locSm ℚ w) φ {α, β} →
    IsEigAt k χ f (normV w) ((((normV w : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) * ((α : ℂ) + β)) ∧ ((α * β : ℂˣ) : ℂ) = χ (normV w : ZMod N)
def EigEx : Prop :=
  ∀ (N k : ℕ) [NeZero N], 1 ≤ k → ∀ (χ : DirichletCharacter ℂ N) (f : CuspForm (Gamma1 N) (k : ℤ)), HasChar k χ f → f ≠ 0 → ∀ a : ℕ → ℂ,
    ∃ g : Eigenform k N χ, ∀ p : ℕ, p.Prime → IsEigAt k χ f p (a p) → g.a p = a p
def ClTwist : Prop :=
  ∀ (N k : ℕ) [NeZero N] (χ ψ : DirichletCharacter ℂ N) (f : CuspForm (Gamma1 N) (k : ℤ)), HasChar k χ f →
    ∃ g : CuspForm (Gamma1 (N * N)) (k : ℤ), HasChar k (DirichletCharacter.changeLevel (dvd_mul_right N N) (χ * ψ ^ 2)) g ∧
      ∀ n : ℕ, coef g n = ψ (n : ZMod N) * coef f n
def MinNew : Prop :=
  ∀ (N k : ℕ) [NeZero N], 1 ≤ k → ∀ (χ : DirichletCharacter ℂ N) (g : Eigenform k N χ),
    ∃ (f : Newform k) (_ : NeZero f.M) (h : Eigenform k f.M f.χ), h.f = f.f ∧ ∀ᶠ p : ℕ in Filter.cofinite, p.Prime → h.a p = g.a p
def CharEq : Prop :=
  ∀ (k N M : ℕ) [NeZero N] [NeZero M], 2 ≤ k → ∀ (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M) (g : Eigenform k N χ)
    (h : Eigenform k M ψ), (∀ᶠ p : ℕ in Filter.cofinite, p.Prime → h.a p = g.a p) →
    ∀ᶠ p : ℕ in Filter.cofinite, p.Prime → χ (p : ZMod N) = ψ (p : ZMod M)
def RepEig : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ π : TR.CuspSub ℚ 2, (∀ v, π.HasInfChar v {((k : ℂ) - 1) / 2, -(((k : ℂ) - 1) / 2)}) →
    ∃ (N : ℕ) (_ : NeZero N) (χ : DirichletCharacter ℂ N) (g : Eigenform k N χ), ∀ᶠ w : Pl ℚ in Filter.cofinite, ∃ α β : ℂˣ,
      π.HasSat w {α, β} ∧ g.a (normV w) = (((normV w : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) * ((α : ℂ) + β) ∧
        ((α * β : ℂˣ) : ℂ) = χ (normV w : ZMod N)
def RepNewAE : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (j : ℤ) (π : TR.CuspSub ℚ 2), (∀ v, π.HasInfChar v {1 / 2 + (j : ℂ), 3 / 2 - (k : ℂ) + (j : ℂ)}) →
    ∃ f : Newform k, ∀ᶠ w : HeightOneSpectrum (𝓞 ℚ) in Filter.cofinite, ∃ B, π.HasSat w B ∧
      ((algSat 2 (normV w) B).map fun b => X - C ((normV w : ℂ) ^ j * b)).prod = f.heckePoly (normV w)
end UpperTheory.V.Br


