-- Prove2me | Definitions.hex_10.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TransferToDefiniteQuaternion
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_TransferToDefiniteQuaternion
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T15:02:30.998207+00:00
-- url     : https://prove2.me/theorems/10039328-0f24-50be-ac8c-67c9fefc8e3f
-- title:
--   Transfer To Definite Quaternion
-- statement:
--   Definitions and structural lemmas for Transfer To Definite Quaternion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TransferToDefiniteQuaternion.lean

import Mathlib
import Definitions.hex_20.hex_06.Def_CompanionTheory_EightfoldTheory_VariationTheory_PublishedTheorems_ImportsAlt
import Definitions.hex_72.hex_cf.Def_CompanionTheory_EightfoldTheory_VariationTheory_SelfDualForms_SelfDualWeylChambers_Imports
import Theorems.hex_ca.hex_49.Thm_Formalism_BaseCaseIdentities_OrdGE_neg
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_08.hex_21.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_neg
import Theorems.hex_51.hex_fd.Thm_Formalism_FourierDecayAlt_P_Fr3_zc
import Theorems.hex_cc.hex_e1.Thm_Formalism_FourierDecayAlt_P_Fr9_zc
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b8.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_neg
import Theorems.hex_26.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_neg
import Theorems.hex_67.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Bdd_neg
import Theorems.hex_92.hex_f5.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_neg
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_a9.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_neg
import Theorems.hex_a2.hex_b2.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_neg
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_8f.hex_e0.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_neg
import Theorems.hex_62.hex_78.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_neg
import Theorems.hex_6d.hex_66.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_neg
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_ad.hex_82.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_neg
import Theorems.hex_96.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_neg
import Theorems.hex_99.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_neg
import Theorems.hex_78.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_neg
import Theorems.hex_bc.hex_ca.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_neg
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_b1.hex_49.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_neg
import Theorems.hex_b2.hex_97.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_neg
import Theorems.hex_d7.hex_67.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_neg
import Theorems.hex_69.hex_e6.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_neg
import Theorems.hex_e7.hex_fb.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_neg
import Theorems.hex_20.hex_30.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_neg
import Theorems.hex_ba.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_neg
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_b8.hex_08.Thm_Formalism_L2_Ker_TorS_neg
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_d2.hex_d7.Thm_Formalism_MainNotions_BridgeCSB_Fil_neg
import Theorems.hex_73.hex_41.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMult_neg
import Theorems.hex_85.hex_77.Thm_Formalism_MainNotions_G_Joints_HomD_neg
import Theorems.hex_0b.hex_ec.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_neg
import Theorems.hex_e8.hex_aa.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_neg
import Theorems.hex_4d.hex_c9.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_neg
import Theorems.hex_4d.hex_4b.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_neg
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_dd.hex_0c.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_neg
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_2b.hex_cc.Thm_GlobalTheory_ProjVar_Var_HasVal_neg
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_eb.hex_04.Thm_GlobalTheory_ThetaBundleSym_HasFactor_neg
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_ThetaModelGroup_IsLevel_neg
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_b8.hex_59.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_neg_09f9430af1eb
import Theorems.hex_d0.hex_e6.Thm_PI_TermsAtPtFiniteW_IntE_neg
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep UpperTheory.V.Af UpperTheory.V UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix NNReal
namespace GlobalTheory.TfJl
def JacquetLanglandsQuaternion : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (Q : DefQuat F) (lam : InfinitePlace F → DomWeight 2)
    (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (InfinitePlace F → GL (Fin 2) ℂ) V), IsOuter lam ρ →
    (∀ v, (lam v).w 1 < (lam v).w 0) → ∀ τ : SmIrr (GL (Fin 2) (Af F)),
      (Q.Occurs ρ τ ↔ ∃ π : TR.CuspSub F 2, π.IsFinComp τ ∧ ∀ v, π.HasInfChar v ((GlobalTheory.UnitaryBC.infOfWeight (lam v)).map Neg.neg))
def TransferToDefiniteQuaternion : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (D : LDat F ι) (Q : DefQuat F), D.Cmp Q →
    ∀ (n : InfinitePlace F → ℕ) (e : InfinitePlace F → ℤ), (∀ v, n v ≠ 0) → ∀ (π : TR.CuspSub F 2), π.IsRegAlg →
    (∀ v, π.HasInfChar v (infOf ![-e v, -e v - n v - 1])) → ∀ (c : Pl F → ℕ) (ω : (Af F)ˣ →* ℂˣ) (x : π.V) (mu : Pl F → ℂ), x ≠ 0 →
    (∀ w, x ∈ Hi.fixd (π.locRep w) (K1 w (c w)) ∧ Uop w (π.locRep w) (c w) x = mu w • x) → (∀ z, π.finPart (zc F z) x = (ω z : ℂ) • x) →
    ∃ f ∈ Sp Q (D.R n e) c ω, f ≠ 0 ∧ ∀ w, Hk (Wt n) w (c w) f = mu w • f
def NarrowJL3 : Prop := TransferToDefiniteQuaternion ∧ FromD
end GlobalTheory.TfJl


