-- Prove2me | Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:40:15.388866+00:00
-- url     : https://prove2.me/theorems/bc9e5524-724e-57e0-b6cf-94f6a44f6bf5
-- title:
--   All Rows Of
-- statement:
--   Definitions and structural lemmas for All Rows Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/AllRowsOf.lean

import Mathlib
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_00.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_CylinderCountFamily
import Definitions.hex_2e.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JCountP
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_af.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUniUpMul
import Theorems.hex_f5.hex_47.Thm_Formalism_DoubleCosetMeasures_P_GLRed_red_surj
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_e2.hex_e2.Thm_Formalism_FourierDecayAlt_P_A5x3_finite_quot
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_37.hex_cf.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_monicOf_coeff
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_38.hex_64.Thm_Formalism_L2_SG_Closed_AutKCompact_holds
import Theorems.hex_8f.hex_20.Thm_Formalism_L2_SG_Closed_GfUnimod_holds
import Theorems.hex_bc.hex_a8.Thm_Formalism_L2_SG_Pf_RConvFExistsPf_convergent_reduction_exists
import Theorems.hex_cf.hex_f7.Thm_Formalism_L2_SG_Pf_RedConj0Pf_reduction_conjugacy
import Theorems.hex_be.hex_72.Thm_Formalism_L2_SG_Pf_RedExists0Pf_reduction_exists
import Theorems.hex_ec.hex_04.Thm_Formalism_L2_SG_Pf_RowDictPf_card_res_host
import Theorems.hex_ef.hex_91.Thm_Formalism_L2_SG_Pf_RowDictPf_card_wB
import Theorems.hex_20.hex_8b.Thm_Formalism_L2_SG_Pf_RowDictPf_choose_congr
import Theorems.hex_df.hex_32.Thm_Formalism_L2_SG_Pf_RowDictPf_coeff_monicOf
import Theorems.hex_89.hex_99.Thm_Formalism_L2_SG_Pf_RowDictPf_f_eq
import Theorems.hex_9a.hex_9e.Thm_Formalism_L2_SG_Pf_RowDictPf_goodAt_mul
import Theorems.hex_a7.hex_5e.Thm_Formalism_L2_SG_Pf_RowDictPf_incl_mem_Lf
import Theorems.hex_4a.hex_05.Thm_Formalism_L2_SG_Pf_RowDictPf_isOpen_Kset
import Theorems.hex_6f.hex_be.Thm_Formalism_L2_SG_Pf_RowDictPf_level_mem
import Theorems.hex_df.hex_10.Thm_Formalism_L2_SG_Pf_RowDictPf_level_ne_zero
import Theorems.hex_19.hex_d6.Thm_Formalism_L2_SG_Pf_RowDictPf_monicOf_coeff
import Theorems.hex_97.hex_6b.Thm_Formalism_L2_SG_Pf_RowDictPf_redExists_of
import Theorems.hex_a7.hex_7c.Thm_Formalism_L2_SG_Pf_RowDictPf_redMat_iff
import Theorems.hex_f0.hex_a3.Thm_Formalism_L2_SG_Pf_RowDictPf_smul_Lf_wLf
import Theorems.hex_5d.hex_43.Thm_Formalism_L2_SG_Pf_foldReady_holds
import Theorems.hex_ee.hex_f7.Thm_Formalism_L2_SG_Pf_one_mem_Kg
import Theorems.hex_e3.hex_49.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_inv
import Theorems.hex_9d.hex_23.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_mul
import Theorems.hex_c1.hex_69.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_mv
import Theorems.hex_45.hex_bf.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_one
import Theorems.hex_0a.hex_8a.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_inv_mul
import Theorems.hex_00.hex_1a.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_mul
import Theorems.hex_d7.hex_1b.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_one
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_88.hex_86.Thm_GlobalTheory_UnipotentUpperMul_isUniUp_mul
import Theorems.hex_97.hex_7f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_finite_quot_bc450d17568e
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_3a.hex_38.Thm_PIW_AdelClassFin_DictGen_fmat_inv_mul
import Theorems.hex_f0.hex_7f.Thm_PI_WAU_B_fmat_inv_mul
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Polynomial Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict
open scoped InnerProductSpace
namespace Formalism.L2.SG.AllRowsOf
section Events
variable {D : D7} (X : HidaSetting D)
open Classical in

def egA (a : MonoidAlgebra ℂ (G0g D.nd)) (x : X.B.I.Gf) : ℂ :=
  if h : x ∈ X.B.I.Kset ∧ ∃ γ : G0g D.nd, GoodAt X x γ then
    a.coeff (Classical.choose h.2) / ((X.B.μf (X.B.I.Kg X.B.g)).toReal : ℂ)
  else 0
def tupOf (a : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), Fin D.R.r → ZMod (D.host.g kv.1)) : Tup2 D :=
  haveI : ∀ k, Fact (D.host.g k).Prime := fun k => ⟨D.host.g_prime k⟩
  fun k v => Formalism.CyclotomicNorms.monicOf (a ⟨k, v⟩)
def ES (S : Set (Tup2 D)) : MonoidAlgebra ℂ (G0g D.nd) :=
  haveI : ∀ k, NeZero (D.host.g k) := fun k => ⟨(D.host.g_prime k).ne_zero⟩
  haveI : ∀ k, Fact (D.host.g k).Prime := fun k => ⟨D.host.g_prime k⟩
  MonoidAlgebra.ofCoeff <| Finsupp.equivFunOnFinite.symm fun g : G0g D.nd =>
    ∑ᶠ a : (∀ kv : (Σ k : Fin 2, D.nd.PlG k), (Fin D.R.r → ZMod (D.host.g kv.1))),
      (open Classical in if tupOf a ∈ S then
        ∏ kv : (Σ k : Fin 2, D.nd.PlG k), (D.ntypes.eSer kv.1 (Formalism.CyclotomicNorms.monicOf (a kv))).coeff (g kv) else 0)
def eT (S : Set (Tup2 D)) : X.B.I.Gf → ℂ :=
  X.B.I.convF X.B.μf X.B.e (egA X (ES S))
open Classical in

def ReT (S : Set (Tup2 D)) : X.B.I.L2 X.B.μf X.B.fund →L[ℂ] X.B.I.L2 X.B.μf X.B.fund :=
  if h : ∃ T, X.B.I.IsRConvF X.B.μf X.B.fund X.B.R (eT X S) T then Classical.choose h else 0
def dimX (S : Set (Tup2 D)) : ℕ := X.B.I.Dcount X.B.σs X.B.μf X.B.fund X.B.R (ReT X S)
end Events
section Props
variable {D : D7} (X : HidaSetting D)
def EJIdem (D : D7) (ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ) : Prop :=
  ∀ k : Fin 2, eJk D k (ψ₀ k) * eJk D k (ψ₀ k) = eJk D k (ψ₀ k)
def EtUniv : Prop := eT X Set.univ = X.B.e
def EtOne (ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ) : Prop :=
  ∀ (k : Fin 2) (S : Finset (Tup D k)),
    (eT X (cyl D k (S : Set (Tup D k))) 1).re =
      (X.B.e 1).re * ∑ t ∈ S, ∏ v, wtOf D k (eJk D k (ψ₀ k)) (t v)
def EtInt : Prop := ∀ S : Set (Tup2 D), Integrable (eT X S) X.B.μf
def RowsLab : Prop :=
  ∃ (lab : ∀ k, Fin D.what₂.Dall → D.nd.PlG k → (ZMod (D.host.g k))[X]) (inc : Fin D.what₂.Drows → Fin D.what₂.Dall),
    (∀ k σ v, IsLabel D k (lab k σ v)) ∧
    (∀ S : Set (Tup2 D), dimX X S = Nat.card {τ : Fin D.what₂.Dall // (fun k => lab k τ) ∈ S}) ∧
    Function.Injective inc ∧ (∀ k σ, lab k (inc σ) = D.nd.lab k (D.what₂.ft σ)) ∧
    ∀ τ : Fin D.what₂.Dall, D.ntypes.goodTuple (fun k => lab k τ) ↔ τ ∈ Set.range inc
end Props
section EJ
theorem eDat_idem (g N : ℕ) [NeZero g] (P : Matrix (Fin N) (Fin N) (ZMod g) → Prop)
    (φ : Matrix (Fin N) (Fin N) (ZMod g) → ZMod g) (ψ₀ : AddChar (ZMod g) ℂ)
    (h1 : P 1) (hmul : ∀ u v : GL (Fin N) (ZMod g), P (u : Matrix (Fin N) (Fin N) (ZMod g)) →
      P (v : Matrix (Fin N) (Fin N) (ZMod g)) → P ((u * v : GL (Fin N) (ZMod g)) : Matrix (Fin N) (Fin N) (ZMod g)))
    (hφ : ∀ u v : GL (Fin N) (ZMod g), P (u : Matrix (Fin N) (Fin N) (ZMod g)) →
      P (v : Matrix (Fin N) (Fin N) (ZMod g)) →
      φ ((u * v : GL (Fin N) (ZMod g)) : Matrix (Fin N) (Fin N) (ZMod g)) =
        φ (u : Matrix (Fin N) (Fin N) (ZMod g)) + φ (v : Matrix (Fin N) (Fin N) (ZMod g))) :
    eDat g N P φ ψ₀ * eDat g N P φ ψ₀ = eDat g N P φ ψ₀ := by
  classical
  set J := Finset.univ.filter (fun u : GL (Fin N) (ZMod g) => P (u : Matrix (Fin N) (Fin N) (ZMod g))) with hJ
  set χ : GL (Fin N) (ZMod g) → ℂ := fun u => (ψ₀ (φ (u : Matrix (Fin N) (Fin N) (ZMod g))))⁻¹ with hχ
  set A : MonoidAlgebra ℂ (GL (Fin N) (ZMod g)) := ∑ u ∈ J, MonoidAlgebra.single u (χ u) with hA
  have hE : eDat g N P φ ψ₀ = ((J.card : ℂ)⁻¹) • A := by
    simp only [eDat, hJ, hA, hχ]
  have h1J : (1 : GL (Fin N) (ZMod g)) ∈ J := by
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa using h1
  have hcard : (J.card : ℂ) ≠ 0 := by
    have : 0 < J.card := Finset.card_pos.mpr ⟨1, h1J⟩
    exact_mod_cast this.ne'
  have hχmul : ∀ u ∈ J, ∀ v ∈ J, χ u * χ v = χ (u * v) := by
    intro u hu v hv
    have hu' : P (u : Matrix (Fin N) (Fin N) (ZMod g)) := (Finset.mem_filter.mp hu).2
    have hv' : P (v : Matrix (Fin N) (Fin N) (ZMod g)) := (Finset.mem_filter.mp hv).2
    simp only [hχ]
    rw [hφ u v hu' hv', AddChar.map_add_eq_mul, mul_inv]
  have hshift : ∀ u ∈ J, ∑ v ∈ J, MonoidAlgebra.single (u * v) (χ (u * v)) =
      ∑ w ∈ J, MonoidAlgebra.single w (χ w) := by
    intro u hu
    have hu' : P (u : Matrix (Fin N) (Fin N) (ZMod g)) := (Finset.mem_filter.mp hu).2
    have hsub : J.image (fun v => u * v) ⊆ J := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmul u v hu' (Finset.mem_filter.mp hv).2
    have hinj : Set.InjOn (fun v => u * v) (J : Set (GL (Fin N) (ZMod g))) := fun a _ b _ h => mul_left_cancel h
    have heq : J.image (fun v => u * v) = J :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj])
    rw [← Finset.sum_image (f := fun w => MonoidAlgebra.single w (χ w)) hinj, heq]
  have hAA : A * A = (J.card : ℂ) • A := by
    rw [hA, Finset.sum_mul_sum]
    have : ∀ u ∈ J, ∑ v ∈ J, MonoidAlgebra.single u (χ u) * MonoidAlgebra.single v (χ v) =
        ∑ w ∈ J, MonoidAlgebra.single w (χ w) := by
      intro u hu
      rw [← hshift u hu]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [MonoidAlgebra.single_mul_single, hχmul u hu v hv]
    rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [hE, smul_mul_smul_comm, hAA, smul_smul]
  congr 1
  field_simp
theorem isUniUp_mul {R : Type} [CommRing R] {N : ℕ} {M M' : Matrix (Fin N) (Fin N) R} (hM : IsUniUp M)
    (hM' : IsUniUp M') : IsUniUp (M * M') := by
  first | exact GlobalTheory.UnipotentUpperMul.isUniUp_mul .. | (apply GlobalTheory.UnipotentUpperMul.isUniUp_mul <;> assumption) | (intros; apply GlobalTheory.UnipotentUpperMul.isUniUp_mul <;> assumption) | (apply @GlobalTheory.UnipotentUpperMul.isUniUp_mul <;> assumption) | (intros; apply @GlobalTheory.UnipotentUpperMul.isUniUp_mul <;> assumption) | (apply @GlobalTheory.UnipotentUpperMul.isUniUp_mul <;> first | assumption | infer_instance) | exact @GlobalTheory.UnipotentUpperMul.isUniUp_mul R ‹_› N M M' hM hM' | exact @GlobalTheory.UnipotentUpperMul.isUniUp_mul R ‹_› N M M' hM | exact @GlobalTheory.UnipotentUpperMul.isUniUp_mul R ‹_› N M M' | exact @GlobalTheory.UnipotentUpperMul.isUniUp_mul R ‹_› N M | exact @GlobalTheory.UnipotentUpperMul.isUniUp_mul R ‹_› N | exact @GlobalTheory.UnipotentUpperMul.isUniUp_mul R ‹_› | exact @GlobalTheory.UnipotentUpperMul.isUniUp_mul R
theorem mul_entry_add {R : Type} [CommRing R] {N : ℕ} {M M' : Matrix (Fin N) (Fin N) R} (hM : IsUniUp M)
    (hM' : IsUniUp M') {a b : Fin N} (hab : a < b) (hgap : ∀ j : Fin N, a < j → j < b → M a j * M' j b = 0) :
    (M * M') a b = M a b + M' a b := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add a b (ne_of_lt hab) ?_]
  · rw [(hM a a).2 rfl, (hM' b b).2 rfl, one_mul, mul_one, add_comm]
  · rintro x ⟨hxa, hxb⟩
    rcases lt_trichotomy x a with h | h | h
    · rw [(hM a x).1 h, zero_mul]
    · exact absurd h hxa
    · rcases lt_trichotomy x b with h' | h' | h'
      · exact hgap x h h'
      · exact absurd h' hxb
      · rw [(hM' x b).1 h', mul_zero]
theorem entN_mul_add {R : Type} [CommRing R] {N : ℕ} {M M' : Matrix (Fin N) (Fin N) R} (hM : IsUniUp M)
    (hM' : IsUniUp M') {a b : ℕ} (hab : a < b) (hgap : ∀ j : ℕ, a < j → j < b → entN M' j b = 0) :
    entN (M * M') a b = entN M a b + entN M' a b := by
  unfold entN
  by_cases h : a < N ∧ b < N
  · rw [dif_pos h, dif_pos h, dif_pos h]
    refine mul_entry_add hM hM' (Fin.mk_lt_mk.mpr hab) fun j hj1 hj2 => ?_
    have h0 := hgap j.1 (Fin.lt_def.mp hj1) (Fin.lt_def.mp hj2)
    unfold entN at h0
    rw [dif_pos ⟨j.2, h.2⟩] at h0
    simp only [Fin.eta] at h0
    rw [h0, mul_zero]
  · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
theorem entN_one_ne' {R : Type} [CommRing R] {N : ℕ} {a b : ℕ} (h : a ≠ b) :
    entN (1 : Matrix (Fin N) (Fin N) R) a b = 0 := by
  unfold entN
  split_ifs with hh
  · exact Matrix.one_apply_ne fun e => h (congrArg Fin.val e)
  · rfl
theorem phiJ_mul {g kk s N : ℕ} {u v : Matrix (Fin N) (Fin N) (ZMod g)} (hu : IsUniUp u) (hv : IsUniUp v)
    (hvJ : ∀ a, s ≤ a → a < s + kk → entN v a (s + kk) = 0) :
    phiJ kk s (u * v) = phiJ kk s u + phiJ kk s v := by
  have hc : ∀ a, entN (u * v) a (a + 1) = entN u a (a + 1) + entN v a (a + 1) := fun a =>
    entN_mul_add hu hv (by omega) (fun j h1 h2 => by omega)
  have e1 : ∀ i, entN (u * v) (s + kk + 1 + i) (s + kk + 2 + i) =
      entN u (s + kk + 1 + i) (s + kk + 2 + i) + entN v (s + kk + 1 + i) (s + kk + 2 + i) := fun i => by
    have h := hc (s + kk + 1 + i)
    rwa [show s + kk + 1 + i + 1 = s + kk + 2 + i by omega] at h
  unfold phiJ
  simp only [hc, e1, Finset.sum_add_distrib]
  split_ifs with hs
  · rw [entN_mul_add hu hv (by omega) (fun j h1 h2 => hvJ j (by omega) h2)]
    ring
  · ring
theorem J_mul {g kk s N : ℕ} {u v : Matrix (Fin N) (Fin N) (ZMod g)}
    (hu : IsUniUp u ∧ ∀ a, s ≤ a → a < s + kk → entN u a (s + kk) = 0)
    (hv : IsUniUp v ∧ ∀ a, s ≤ a → a < s + kk → entN v a (s + kk) = 0) :
    IsUniUp (u * v) ∧ ∀ a, s ≤ a → a < s + kk → entN (u * v) a (s + kk) = 0 := by
  refine ⟨isUniUp_mul hu.1 hv.1, fun a h1 h2 => ?_⟩
  rw [entN_mul_add hu.1 hv.1 h2 (fun j hj1 hj2 => hv.2 j (by omega) hj2), hu.2 a h1 h2, hv.2 a h1 h2, add_zero]
theorem eJ_idem (g N kk s : ℕ) [NeZero g] (ψ₀ : AddChar (ZMod g) ℂ) :
    eJ g N kk s ψ₀ * eJ g N kk s ψ₀ = eJ g N kk s ψ₀ := by
  unfold eJ
  refine eDat_idem g N _ _ ψ₀ ⟨fun a b => ⟨fun h => Matrix.one_apply_ne (ne_of_lt h).symm, fun h => by
      rw [h, Matrix.one_apply_eq]⟩, fun a _ h2 => entN_one_ne' (by omega)⟩ ?_ ?_
  · intro u v hu hv
    rw [Units.val_mul]
    exact J_mul hu hv
  · intro u v hu hv
    rw [Units.val_mul]
    exact phiJ_mul hu.1 hv.1 hv.2
theorem ejIdem_holds (D : D7) (ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ) : EJIdem D ψ₀ := by
  intro k
  have : NeZero (D.host.g k) := ⟨(D.host.g_prime k).ne_zero⟩
  exact eJ_idem _ _ _ _ (ψ₀ k)
end EJ
section Ops
variable {D : D7} (X : HidaSetting D)
theorem isRConvF_unique {f : X.B.I.Gf → ℂ} {T T' : X.B.I.L2 X.B.μf X.B.fund →L[ℂ] X.B.I.L2 X.B.μf X.B.fund}
    (h : X.B.I.IsRConvF X.B.μf X.B.fund X.B.R f T) (h' : X.B.I.IsRConvF X.B.μf X.B.fund X.B.R f T') : T = T' := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [h.2 x y, h'.2 x y]
theorem isRConvF_exists {f : X.B.I.Gf → ℂ} (hf : Integrable f X.B.μf) :
    ∃ T, X.B.I.IsRConvF X.B.μf X.B.fund X.B.R f T := by
  have hFR := Formalism.L2.SG.Pf.foldReady_holds X.B.I
  exact Formalism.L2.SG.Pf.RConvFExistsPf.convergent_reduction_exists X.B.I X.B.μf (Formalism.L2.SG.Closed.GfUnimod_holds X.B.I X.B.μf)
    hFR.2.1 hFR.2.2.2.1 X.B.fund X.B.fund_spec X.B.R X.B.R_spec f hf
theorem reT_spec (hI : EtInt X) (S : Set (Tup2 D)) :
    X.B.I.IsRConvF X.B.μf X.B.fund X.B.R (eT X S) (ReT X S) := by
  classical
  have h := isRConvF_exists X (hI S)
  unfold ReT
  rw [dif_pos h]
  exact Classical.choose_spec h
theorem reT_univ (hU : EtUniv X) (hI : EtInt X) : ReT X Set.univ = X.B.Re := by
  have h := reT_spec X hI Set.univ
  rw [hU] at h
  exact isRConvF_unique X h X.B.Re_spec
end Ops
section EtIntPf
open Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.RowDictPf
variable {D : D7} (X : HidaSetting D)
theorem egA_mul (a : MonoidAlgebra ℂ (G0g D.nd)) (x : X.B.I.Gf) {k : X.B.I.Gf} (hk : k ∈ X.B.I.Kg X.B.g) :
    egA X a (x * k) = egA X a x := by
  unfold egA
  by_cases hx : x ∈ X.B.I.Kset
  · have hxk : x * k ∈ X.B.I.Kset := K_mul _ hx hk.1
    have hpred : (fun γ => GoodAt X (x * k) γ) = (fun γ => GoodAt X x γ) :=
      funext fun γ => propext (goodAt_mul X hx hk γ)
    by_cases hE : ∃ γ, GoodAt X x γ
    · have hE' : ∃ γ, GoodAt X (x * k) γ := by rw [hpred]; exact hE
      rw [dif_pos ⟨hxk, hE'⟩, dif_pos ⟨hx, hE⟩, choose_congr hpred hE' hE]
    · have hE' : ¬ ∃ γ, GoodAt X (x * k) γ := by rw [hpred]; exact hE
      rw [dif_neg (fun h => hE' h.2), dif_neg (fun h => hE h.2)]
  · have hxk : x * k ∉ X.B.I.Kset := by
      intro h
      apply hx
      have := K_mul _ h (K_inv _ hk.1)
      rwa [mul_inv_cancel_right] at this
    rw [dif_neg (fun h => hxk h.1), dif_neg (fun h => hx h.1)]
theorem egA_of_not_mem (a : MonoidAlgebra ℂ (G0g D.nd)) {x : X.B.I.Gf} (hx : x ∉ X.B.I.Kset) : egA X a x = 0 := by
  unfold egA
  rw [dif_neg (fun h => hx h.1)]
theorem eT_mul (S : Set (Tup2 D)) (x : X.B.I.Gf) {k : X.B.I.Gf} (hk : k ∈ X.B.I.Kg X.B.g) :
    eT X S (x * k) = eT X S x := by
  unfold eT AutInst.convF
  congr 1
  funext y
  rw [← mul_assoc, egA_mul X _ _ hk]
theorem isLocallyConstant_eT (S : Set (Tup2 D)) : IsLocallyConstant (eT X S) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hopen : IsOpen (X.B.I.Kg X.B.g) := X.B.I.topf_open X.B.g (Nat.one_le_iff_ne_zero.2 (level_ne_zero X))
  have h1 : (1 : X.B.I.Gf) ∈ X.B.I.Kg X.B.g :=
    ⟨K_one _, fun y _ => ⟨0, zero_mem _, by rw [fmat_one, sub_self, Matrix.zero_mulVec, smul_zero]⟩⟩
  have hop : IsOpen ((fun y => x⁻¹ * y) ⁻¹' X.B.I.Kg X.B.g) := hopen.preimage (continuous_const.mul continuous_id)
  have hmem : x ∈ (fun y => x⁻¹ * y) ⁻¹' X.B.I.Kg X.B.g := by
    show x⁻¹ * x ∈ X.B.I.Kg X.B.g
    rw [inv_mul_cancel]; exact h1
  filter_upwards [hop.mem_nhds hmem] with y hy
  have := eT_mul X S x hy
  rwa [mul_inv_cancel_left] at this
theorem eT_of_not_mem (S : Set (Tup2 D)) {x : X.B.I.Gf} (hx : x ∉ X.B.I.Kset) : eT X S x = 0 := by
  unfold eT AutInst.convF
  have h0 : (fun y => X.B.e y * egA X (ES S) (y⁻¹ * x)) = fun _ => 0 := by
    funext y
    by_cases hy : X.B.e y = 0
    · rw [hy, zero_mul]
    · have hyK : y ∈ X.B.I.Kset := X.B.e_adm.2.2.2.2.1 y hy
      have hz : y⁻¹ * x ∉ X.B.I.Kset := by
        intro h
        apply hx
        have := K_mul _ hyK h
        rwa [mul_inv_cancel_left] at this
      rw [egA_of_not_mem X _ hz, mul_zero]
  rw [h0, integral_zero]
theorem etInt_holds : EtInt X := by
  intro S
  have hc : Continuous (eT X S) := (isLocallyConstant_eT X S).continuous
  have hK : IsCompact X.B.I.Kset := Formalism.L2.SG.Closed.AutKCompact_holds X.B.I
  have hon : IntegrableOn (eT X S) X.B.I.Kset X.B.μf :=
    hc.continuousOn.integrableOn_compact' hK (isOpen_Kset X).measurableSet
  exact hon.integrable_of_forall_notMem_eq_zero fun x hx => eT_of_not_mem X S hx
end EtIntPf
section EtUnivPf
open Matrix Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.RowDictPf
local instance factG' {D : D7} (k : Fin 2) : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
local instance neZeroG' {D : D7} (k : Fin 2) : NeZero (D.host.g k) := ⟨(D.host.g_prime k).ne_zero⟩
variable {D : D7} (X : HidaSetting D)
def RedKer : Prop := ∀ x ∈ X.B.I.Kset, GoodAt X x 1 ↔ x ∈ X.B.I.Kg X.B.g
theorem Kg_inv {k : X.B.I.Gf} (hk : k ∈ X.B.I.Kg X.B.g) : k⁻¹ ∈ X.B.I.Kg X.B.g := by
  refine ⟨K_inv _ hk.1, fun y hy => ?_⟩
  obtain ⟨z, hz, hkz⟩ := hk.2 y hy
  refine ⟨-(X.B.I.fmat k⁻¹ *ᵥ z), neg_mem (K_mv _ (K_inv _ hk.1) hz), ?_⟩
  have h1 : X.B.I.fmat k⁻¹ * X.B.I.fmat k = 1 := fmat_inv_mul _ k
  have e : (X.B.I.fmat k⁻¹ - 1) *ᵥ y = -(X.B.I.fmat k⁻¹ *ᵥ ((X.B.I.fmat k - 1) *ᵥ y)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, h1, mul_one, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  rw [e, hkz, Matrix.mulVec_smul, smul_neg]
theorem one_mem_Kg : (1 : X.B.I.Gf) ∈ X.B.I.Kg X.B.g :=
  ⟨K_one _, fun y _ => ⟨0, zero_mem _, by rw [fmat_one, sub_self, Matrix.zero_mulVec, smul_zero]⟩⟩
open Classical in

theorem conv_Kg (x : X.B.I.Gf) :
    X.B.I.convF X.B.μf X.B.e
      (fun z => if z ∈ X.B.I.Kg X.B.g then 1 / ((X.B.μf (X.B.I.Kg X.B.g)).toReal : ℂ) else 0) x = X.B.e x := by
  classical
  set V : ℝ := (X.B.μf (X.B.I.Kg X.B.g)).toReal with hV
  have hopen : IsOpen (X.B.I.Kg X.B.g) := X.B.I.topf_open X.B.g (Nat.one_le_iff_ne_zero.2 (level_ne_zero X))
  have hK : IsCompact X.B.I.Kset := Formalism.L2.SG.Closed.AutKCompact_holds X.B.I
  have hne : X.B.μf (X.B.I.Kg X.B.g) ≠ 0 := hopen.measure_ne_zero X.B.μf ⟨1, one_mem_Kg X⟩
  have hfin : X.B.μf (X.B.I.Kg X.B.g) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono fun z hz => hz.1) hK.measure_lt_top).ne
  have hV0 : (V : ℂ) ≠ 0 := by
    rw [hV]; exact_mod_cast (ENNReal.toReal_pos hne hfin).ne'
  set T : Set X.B.I.Gf := (fun y => x⁻¹ * y) ⁻¹' X.B.I.Kg X.B.g with hT
  have hTm : MeasurableSet T := (hopen.preimage (continuous_const.mul continuous_id)).measurableSet
  have hμT : X.B.μf T = X.B.μf (X.B.I.Kg X.B.g) := measure_preimage_mul X.B.μf x⁻¹ _
  have hfun : (fun y => X.B.e y * (fun z => if z ∈ X.B.I.Kg X.B.g then 1 / (V : ℂ) else 0) (y⁻¹ * x)) =
      T.indicator (fun _ => X.B.e x / (V : ℂ)) := by
    funext y
    by_cases hy : x⁻¹ * y ∈ X.B.I.Kg X.B.g
    · have hy' : y⁻¹ * x ∈ X.B.I.Kg X.B.g := by
        have := Kg_inv X hy
        rwa [_root_.mul_inv_rev, inv_inv] at this
      have hey : X.B.e y = X.B.e x := by
        have := X.B.e_adm.2.2.2.2.2.1 x 1 (one_mem_Kg X) (x⁻¹ * y) hy
        rwa [one_mul, mul_inv_cancel_left] at this
      simp only [if_pos hy', Set.indicator_of_mem (show y ∈ T from hy), hey]
      ring
    · have hy' : y⁻¹ * x ∉ X.B.I.Kg X.B.g := by
        intro h
        apply hy
        have := Kg_inv X h
        rwa [_root_.mul_inv_rev, inv_inv] at this
      simp only [if_neg hy', Set.indicator_of_notMem (show y ∉ T from hy), mul_zero]
  unfold AutInst.convF
  rw [hfun, integral_indicator_const _ hTm, measureReal_def, hμT, ← hV, Complex.real_smul]
  field_simp
theorem sum_eSer' (k : Fin 2) :
    ∑ c : Fin D.R.r → ZMod (D.host.g k), D.ntypes.eSer k (Formalism.CyclotomicNorms.monicOf c) = 1 := by
  classical
  obtain ⟨S, hS, hsum⟩ := D.ntypes.eSer_sum k
  rw [← hsum]
  have hinj : ∀ a b : Fin D.R.r → ZMod (D.host.g k), Formalism.CyclotomicNorms.monicOf a = Formalism.CyclotomicNorms.monicOf b → a = b := by
    intro a b h
    funext i
    have := congrArg (fun p : (ZMod (D.host.g k))[X] => p.coeff i) h
    simpa only [coeff_monicOf] using this
  have himg : ∑ c : Fin D.R.r → ZMod (D.host.g k), D.ntypes.eSer k (Formalism.CyclotomicNorms.monicOf c) =
      ∑ f ∈ Finset.univ.image (fun c : Fin D.R.r → ZMod (D.host.g k) => Formalism.CyclotomicNorms.monicOf c),
        D.ntypes.eSer k f := by
    rw [Finset.sum_image fun a _ b _ h => hinj a b h]
  rw [himg]
  symm
  refine Finset.sum_subset (fun f hf => ?_) fun f _ hf => ?_
  · obtain ⟨hm, hd, -⟩ := (hS f).1 hf
    exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, monicOf_coeff hm hd⟩
  · exact D.ntypes.eSer_zero _ _ fun hh => hf ((hS f).2 hh)
theorem ES_univ_coeff (γ : G0g D.nd) : (ES (D := D) Set.univ).coeff γ = if γ = 1 then 1 else 0 := by
  classical
  unfold ES
  simp only [Finsupp.coe_equivFunOnFinite_symm, Set.mem_univ, if_true]
  rw [finsum_eq_sum_of_fintype,
    ← Fintype.prod_sum (fun (kv : Σ k : Fin 2, D.nd.PlG k) (c : Fin D.R.r → ZMod (D.host.g kv.1)) =>
      (D.ntypes.eSer kv.1 (Formalism.CyclotomicNorms.monicOf c)).coeff (γ kv))]
  have hf : ∀ kv : (Σ k : Fin 2, D.nd.PlG k),
      ∑ c : Fin D.R.r → ZMod (D.host.g kv.1), (D.ntypes.eSer kv.1 (Formalism.CyclotomicNorms.monicOf c)).coeff (γ kv) =
        if γ kv = 1 then 1 else 0 := by
    intro kv
    have h := congrArg (fun t : MonoidAlgebra ℂ (GL (Fin D.R.r) (ZMod (D.host.g kv.1))) => t.coeff (γ kv))
      (sum_eSer' (D := D) kv.1)
    simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h
    rw [h, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h1 h2 h2 <;> first | rfl | (exact absurd h1.symm h2) | (exact absurd h2.symm h1)
  rw [Finset.prod_congr rfl fun kv _ => hf kv, Finset.prod_boole]
  congr 1
  exact propext ⟨fun h => funext fun kv => h kv (Finset.mem_univ _), fun h kv _ => by rw [h]; rfl⟩
open Classical in

theorem egA_univ (hK : RedKer X) (x : X.B.I.Gf) :
    egA X (ES Set.univ) x =
      if x ∈ X.B.I.Kg X.B.g then 1 / ((X.B.μf (X.B.I.Kg X.B.g)).toReal : ℂ) else 0 := by
  classical
  by_cases hx : x ∈ X.B.I.Kset
  · have hE : ∃ γ, GoodAt X x γ := Formalism.L2.SG.Pf.RowDictPf.redExists_of X Formalism.L2.SG.Pf.RedExists0Pf.reduction_exists x hx
    have hγ := Classical.choose_spec hE
    unfold egA
    rw [dif_pos ⟨hx, hE⟩, ES_univ_coeff]
    by_cases hk : x ∈ X.B.I.Kg X.B.g
    · have h1 : GoodAt X x 1 := (hK x hx).2 hk
      have hc : Classical.choose hE = 1 := by
        funext kv
        obtain ⟨P, hP⟩ := Formalism.L2.SG.Pf.RedConj0Pf.reduction_conjugacy X.B.I (wB X (D.naut.plGw kv.1 kv.2)) (D.host.g kv.1)
          (D.host.g_prime kv.1) (by rw [card_wB, card_res_host]) D.R.r X.n_eq.symm x _ _
          ((redMat_iff X _ _ x _).1 (hγ kv)) ((redMat_iff X _ _ x _).1 (h1 kv))
        have hP' : (1 : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) = P⁻¹ * (Classical.choose hE) kv * P := hP
        calc (Classical.choose hE) kv = P * (P⁻¹ * (Classical.choose hE) kv * P) * P⁻¹ := by group
          _ = 1 := by rw [← hP']; group
      rw [if_pos hc, if_pos hk, one_div]
    · have hc : Classical.choose hE ≠ 1 := fun h : Classical.choose hE = 1 => hk ((hK x hx).1 (by rw [← h]; exact hγ))
      rw [if_neg hc, if_neg hk, zero_div]
  · unfold egA
    rw [dif_neg (fun h => hx h.1), if_neg (fun h => hx h.1)]
theorem etUniv_of (hK : RedKer X) : EtUniv X := by
  classical
  funext x
  unfold eT
  have h : egA X (ES Set.univ) =
      fun z => if z ∈ X.B.I.Kg X.B.g then 1 / ((X.B.μf (X.B.I.Kg X.B.g)).toReal : ℂ) else 0 :=
    funext (egA_univ X hK)
  rw [h]
  exact conv_Kg X x
end EtUnivPf
section RedKerPf
open scoped TensorProduct
open Matrix
open Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.RowDictPf
variable {D : D7} (X : HidaSetting D)
theorem goodAt_one_of_mem_Kg {x : X.B.I.Gf} (hx : x ∈ X.B.I.Kg X.B.g) : GoodAt X x 1 := by
  obtain ⟨γ0, h0⟩ := Formalism.L2.SG.Pf.RowDictPf.redExists_of X Formalism.L2.SG.Pf.RedExists0Pf.reduction_exists x hx.1
  intro kv
  have : Fact (1 < D.host.g kv.1) := ⟨(D.host.g_prime kv.1).one_lt⟩
  obtain ⟨b, hb, -⟩ := h0 kv
  refine ⟨b, hb, fun i => ?_⟩
  have hs : ∑ j, ((((1 : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1))) j i).val : ℕ) :
      X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • incl X.B.I (b j) = incl X.B.I (b i) := by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.one_apply_ne hj, ZMod.val_zero, Nat.cast_zero, zero_smul])
      (fun h => absurd (Finset.mem_univ i) h)]
    rw [Matrix.one_apply_eq, ZMod.val_one, Nat.cast_one, one_smul]
  simp only [Pi.one_apply, Units.val_one]
  rw [hs]
  obtain ⟨z, hz, hxz⟩ := hx.2 _ (incl_mem_Lf X (hb.1 i))
  have e : X.B.I.fmat x *ᵥ incl X.B.I (b i) - incl X.B.I (b i) = (X.B.I.fmat x - 1) *ᵥ incl X.B.I (b i) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [e, hxz]
  exact smul_Lf_wLf X _ _ (level_mem X kv) hz
def RedKerOne : Prop := ∀ x ∈ X.B.I.Kset, GoodAt X x 1 → x ∈ X.B.I.Kg X.B.g
theorem redKer_of (h : RedKerOne X) : RedKer X := fun x hx => ⟨h x hx, goodAt_one_of_mem_Kg X⟩
end RedKerPf
section Ctor
variable {D : D7} (X : HidaSetting D)
def allRowsOf (ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ) (hJ : EJIdem D ψ₀) (hU : EtUniv X)
    (hO : EtOne X ψ₀) (hI : EtInt X) (hL : RowsLab X) : AllRows D where
  B := X.B
  n_eq := X.n_eq
  f_eq := Formalism.L2.SG.Pf.RowDictPf.f_eq X
  labAll := Classical.choose hL
  labAll_label := (Classical.choose_spec (Classical.choose_spec hL)).1
  inc := Classical.choose (Classical.choose_spec hL)
  eVec := fun k _ => eJk D k (ψ₀ k)
  eVec_idem := fun k _ => hJ k
  eT := eT X
  ReT := ReT X
  ReT_spec := reT_spec X hI
  eT_univ := hU
  ReT_univ := reT_univ X hU hI
  eT_one := hO
variable {X} {ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ} {hJ : EJIdem D ψ₀} {hU : EtUniv X} {hO : EtOne X ψ₀}
  {hI : EtInt X} {hL : RowsLab X}
end Ctor
section Ctor2
variable {D : D7} (X : HidaSetting D)
def allRowsOfK (ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ) (hK : RedKerOne X) (hO : EtOne X ψ₀)
    (hL : RowsLab X) : AllRows D :=
  allRowsOf X ψ₀ (ejIdem_holds D ψ₀) (etUniv_of X (redKer_of X hK)) hO (etInt_holds X) hL
end Ctor2
section RedQ
open Matrix
open Formalism.L2.SG.Pf.unitaryCongruence
variable (I : AutInst)
def KSub : Subgroup I.Gf where
  carrier := I.Kset
  mul_mem' := fun hx hy => K_mul I hx hy
  one_mem' := K_one I
  inv_mem' := fun hx => K_inv I hx
theorem one_mem_Kg' (m : ℕ) : (1 : I.Gf) ∈ I.Kg m :=
  ⟨K_one I, fun y _ => ⟨0, zero_mem _, by rw [fmat_one, sub_self, Matrix.zero_mulVec, smul_zero]⟩⟩
theorem Kg_mul' (m : ℕ) {x y : I.Gf} (hx : x ∈ I.Kg m) (hy : y ∈ I.Kg m) : x * y ∈ I.Kg m := by
  refine ⟨K_mul I hx.1 hy.1, fun v hv => ?_⟩
  obtain ⟨z, hz, hyz⟩ := hy.2 v hv
  obtain ⟨z', hz', hxz⟩ := hx.2 v hv
  refine ⟨I.fmat x *ᵥ z + z', add_mem (K_mv I hx.1 hz) hz', ?_⟩
  have e : (I.fmat (x * y) - 1) *ᵥ v = I.fmat x *ᵥ ((I.fmat y - 1) *ᵥ v) + (I.fmat x - 1) *ᵥ v := by
    rw [fmat_mul, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.one_mulVec]
    abel
  rw [e, hyz, hxz, Matrix.mulVec_smul, smul_add]
theorem Kg_inv' (m : ℕ) {k : I.Gf} (hk : k ∈ I.Kg m) : k⁻¹ ∈ I.Kg m := by
  refine ⟨K_inv I hk.1, fun y hy => ?_⟩
  obtain ⟨z, hz, hkz⟩ := hk.2 y hy
  refine ⟨-(I.fmat k⁻¹ *ᵥ z), neg_mem (K_mv I (K_inv I hk.1) hz), ?_⟩
  have h1 : I.fmat k⁻¹ * I.fmat k = 1 := fmat_inv_mul I k
  have e : (I.fmat k⁻¹ - 1) *ᵥ y = -(I.fmat k⁻¹ *ᵥ ((I.fmat k - 1) *ᵥ y)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, h1, mul_one, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  rw [e, hkz, Matrix.mulVec_smul, smul_neg]
theorem Kg_conj' (m : ℕ) {x k : I.Gf} (hx : x ∈ I.Kset) (hk : k ∈ I.Kg m) : x * k * x⁻¹ ∈ I.Kg m := by
  refine ⟨K_mul I (K_mul I hx hk.1) (K_inv I hx), fun v hv => ?_⟩
  obtain ⟨z, hz, hkz⟩ := hk.2 _ (K_mv I (K_inv I hx) hv)
  refine ⟨I.fmat x *ᵥ z, K_mv I hx hz, ?_⟩
  have h1 : I.fmat x * I.fmat x⁻¹ = 1 := by rw [← fmat_mul, mul_inv_cancel, fmat_one]
  have e : (I.fmat (x * k * x⁻¹) - 1) *ᵥ v = I.fmat x *ᵥ ((I.fmat k - 1) *ᵥ (I.fmat x⁻¹ *ᵥ v)) := by
    rw [fmat_mul, fmat_mul, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  rw [e, hkz, Matrix.mulVec_smul]
def KgN (m : ℕ) : Subgroup (KSub I) where
  carrier := {x | (x : I.Gf) ∈ I.Kg m}
  mul_mem' := fun hx hy => Kg_mul' I m hx hy
  one_mem' := one_mem_Kg' I m
  inv_mem' := fun hx => Kg_inv' I m hx
instance KgN_normal (m : ℕ) : (KgN I m).Normal := ⟨fun _ hn g => Kg_conj' I m g.2 hn⟩
instance KSub_compact : CompactSpace (KSub I) :=
  isCompact_iff_compactSpace.mp (Formalism.L2.SG.Closed.AutKCompact_holds I)
theorem finite_quot (m : ℕ) (hm : 1 ≤ m) : Finite (KSub I ⧸ KgN I m) :=
  Subgroup.quotient_finite_of_isOpen _ ((I.topf_open m hm).preimage continuous_subtype_val)
def KCRT (m₁ m₂ : ℕ) : Prop := ∀ x ∈ I.Kset, ∃ k₁ ∈ I.Kg m₁, ∃ k₂ ∈ I.Kg m₂, x = k₁ * k₂
open Classical in

def redQ (m₁ m₂ : ℕ) (x : I.Gf) : (KSub I ⧸ KgN I m₁) × (KSub I ⧸ KgN I m₂) :=
  if hx : x ∈ I.Kset then
    ((QuotientGroup.mk (⟨x, hx⟩ : KSub I) : KSub I ⧸ KgN I m₁), (QuotientGroup.mk (⟨x, hx⟩ : KSub I) : KSub I ⧸ KgN I m₂))
  else 1
def redDatumQ (m₁ m₂ : ℕ) (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) (hC : KCRT I m₁ m₂) : I.RedDatum m₁ m₂ where
  G₁ := KSub I ⧸ KgN I m₁
  G₂ := KSub I ⧸ KgN I m₂
  fin₁ := haveI := finite_quot I m₁ h₁; Fintype.ofFinite _
  fin₂ := haveI := finite_quot I m₂ h₂; Fintype.ofFinite _
  red := redQ I m₁ m₂
  red_mul := fun x hx y hy => by
    simp only [redQ, dif_pos hx, dif_pos hy, dif_pos (K_mul I hx hy)]
    rfl
  red_surj := fun a => by
    obtain ⟨u₁, hu₁⟩ := QuotientGroup.mk_surjective a.1
    obtain ⟨u₂, hu₂⟩ := QuotientGroup.mk_surjective a.2
    obtain ⟨k₁, hk₁, k₂, hk₂, he⟩ := hC _ (K_mul I (K_inv I u₁.2) u₂.2)
    have hxK : (u₁ : I.Gf) * k₁ ∈ I.Kset := K_mul I u₁.2 hk₁.1
    refine ⟨(u₁ : I.Gf) * k₁, hxK, ?_⟩
    have hu₂' : (u₂ : I.Gf) = (u₁ : I.Gf) * (k₁ * k₂) := by rw [← he]; group
    simp only [redQ, dif_pos hxK]
    refine Prod.ext ?_ ?_
    · rw [← hu₁]
      refine QuotientGroup.eq.mpr ?_
      show ((u₁ : I.Gf) * k₁)⁻¹ * (u₁ : I.Gf) ∈ I.Kg m₁
      have : ((u₁ : I.Gf) * k₁)⁻¹ * (u₁ : I.Gf) = k₁⁻¹ := by group
      rw [this]; exact Kg_inv' I m₁ hk₁
    · rw [← hu₂]
      refine QuotientGroup.eq.mpr ?_
      show ((u₁ : I.Gf) * k₁)⁻¹ * (u₂ : I.Gf) ∈ I.Kg m₂
      rw [hu₂']
      have : ((u₁ : I.Gf) * k₁)⁻¹ * ((u₁ : I.Gf) * (k₁ * k₂)) = k₂ := by group
      rw [this]; exact hk₂
  red_fib₁ := fun x hx y hy => by
    simp only [redQ, dif_pos hx, dif_pos hy]
    exact QuotientGroup.eq
  red_fib₂ := fun x hx y hy => by
    simp only [redQ, dif_pos hx, dif_pos hy]
    exact QuotientGroup.eq
end RedQ
section AdmPf
open Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.RowDictPf
variable {D : D7} (X : HidaSetting D)
def EtAlg (S : Set (Tup2 D)) : Prop :=
  X.B.I.convF X.B.μf (eT X S) (eT X S) = eT X S ∧ (∀ x, eT X S x⁻¹ = star (eT X S x)) ∧ X.B.I.IsPosType (eT X S)
def EtUnip (k : Fin 2) (S : Set (Tup D k)) : Prop :=
  ∀ x, eT X (cyl D k S) x ≠ 0 → X.B.I.UnipMod (D.host.g (1 - k)) x
end AdmPf
section CountPf
variable {D : D7} (X : HidaSetting D)
def SetBase (I : AutInst) (n₀ : ℕ) (A b : ℝ) (lam : NumberField.InfinitePlace I.F → Fin I.n → ℝ) (g g₀ : ℕ) : Prop :=
  n₀ ≤ I.n ∧ (∃ p q : ℕ, (∀ v, I.pAt v = p ∧ I.qAt v = q) ∧ q ^ 2 ≤ I.n) ∧ 2 ≤ b ∧
    Real.log (Real.log I.rd) ≤ I.n ∧ (∀ v, Formalism.QuantumDeterminants.IsHCParam (lam v)) ∧ (∀ v a, |lam v a| ≤ b ^ 2) ∧
    1 ≤ g ∧ (g : ℝ) ≤ b ^ A ∧ g₀.Prime ∧ 4 * I.n < g₀ ∧ Formalism.MainNotions.S.SplitsCompl I.E g₀
def CountBase (n₀ : ℕ) (Alev C₃ cb : ℝ) : Prop :=
  ∃ b h : ℝ, (∀ k : Fin 2, SetBase X.B.I n₀ Alev b X.B.lam X.B.g (D.host.g (1 - k))) ∧
    (∀ v, Formalism.QuantumDeterminants.GapAtLeast (X.B.I.ε v) (X.B.lam v) h) ∧
    C₃ * (X.B.I.n : ℝ) ^ 19 * (X.B.I.f : ℝ) ^ 5 * Real.log (b * X.B.I.rd) ≤ h ∧
    Real.log (X.B.I.f : ℝ) ≤ Real.sqrt (X.B.I.n : ℝ) ∧
    Real.log (Real.log b) ≤ cb * (X.B.I.n : ℝ) * (X.B.I.f : ℝ) * Real.log (X.B.I.n : ℝ) ∧
    0 < X.B.I.Dstar (Formalism.MainNotions.PlaceDegreeData.fdegAll X.B.I X.B.σ X.B.w) X.B.μf X.B.fund X.B.e
variable {X} {ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ} {hJ : EJIdem D ψ₀} {hU : EtUniv X} {hO : EtOne X ψ₀}
  {hI : EtInt X} {hL : RowsLab X}
end CountPf
section FinalK
variable {D : D7} (X : HidaSetting D)
end FinalK
section Count
end Count
section RowsLabPf
open Formalism.L2.SG.Pf.RowDictPf
variable {D : D7} (X : HidaSetting D)
open Classical in

def labT : Finset (Tup2 D) :=
  haveI : ∀ k, NeZero (D.host.g k) := fun k => ⟨(D.host.g_prime k).ne_zero⟩
  (Finset.univ.image (tupOf (D := D))).filter (fun t => ∀ k v, IsLabel D k (t k v))
open Classical in

def RowsAdd : Prop := ∀ S : Set (Tup2 D), dimX X S = ∑ t ∈ labT, if t ∈ S then dimX X {t} else 0
open Classical in

def RowsGood : Prop :=
  (∀ σ k v, IsLabel D k (D.nd.lab k (D.what₂.ft σ) v)) ∧ (∀ σ, D.ntypes.goodTuple (fun k => D.nd.lab k (D.what₂.ft σ))) ∧
    ∀ t ∈ (labT (D := D)), D.ntypes.goodTuple t →
      (Finset.univ.filter fun σ => (fun k => D.nd.lab k (D.what₂.ft σ)) = t).card = dimX X {t}
end RowsLabPf
open Matrix
open scoped TensorProduct
section UnipPf
open Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.RowDictPf
variable {D : D7} (X : HidaSetting D)
end UnipPf
section UnipPf2
open Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.RowDictPf
local instance factG'' {D : D7} (k : Fin 2) : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
local instance neZeroG'' {D : D7} (k : Fin 2) : NeZero (D.host.g k) := ⟨(D.host.g_prime k).ne_zero⟩
variable {D : D7} (X : HidaSetting D)
def RedKerP (k : Fin 2) : Prop :=
  ∀ x ∈ X.B.I.Kset, (∀ v : D.nd.PlG k, RedMat X (D.naut.plGw k v) (D.host.g k) x 1) → x ∈ X.B.I.Kg (D.host.g k)
end UnipPf2
section RedKerOnePf
open Formalism.L2.SG.Pf.unitaryCongruence
theorem Kg_inter (I : AutInst) {a b : ℕ} (hab : Nat.Coprime a b) {x : I.Gf} (ha : x ∈ I.Kg a) (hb : x ∈ I.Kg b) :
    x ∈ I.Kg (a * b) := by
  refine ⟨ha.1, fun v hv => ?_⟩
  obtain ⟨za, hza, ea⟩ := ha.2 v hv
  obtain ⟨zb, hzb, eb⟩ := hb.2 v hv
  have hZ : Nat.gcdA a b * (a : ℤ) + Nat.gcdB a b * (b : ℤ) = 1 := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hab, Nat.cast_one] at h
    linarith [h]
  have huw : ((Nat.gcdA a b : ℤ) : I.E ⊗[I.F] Af I.F) * (a : I.E ⊗[I.F] Af I.F) +
      ((Nat.gcdB a b : ℤ) : I.E ⊗[I.F] Af I.F) * (b : I.E ⊗[I.F] Af I.F) = 1 := by
    have h := congrArg (fun z : ℤ => (z : I.E ⊗[I.F] Af I.F)) hZ
    push_cast at h
    exact h
  set u : I.E ⊗[I.F] Af I.F := ((Nat.gcdA a b : ℤ) : I.E ⊗[I.F] Af I.F)
  set w : I.E ⊗[I.F] Af I.F := ((Nat.gcdB a b : ℤ) : I.E ⊗[I.F] Af I.F)
  have hu : ∀ z ∈ I.Lf, u • z ∈ I.Lf := fun z hz => by
    show ((Nat.gcdA a b : ℤ) : I.E ⊗[I.F] Af I.F) • z ∈ I.Lf
    rw [Int.cast_smul_eq_zsmul]; exact zsmul_mem hz _
  have hw : ∀ z ∈ I.Lf, w • z ∈ I.Lf := fun z hz => by
    show ((Nat.gcdB a b : ℤ) : I.E ⊗[I.F] Af I.F) • z ∈ I.Lf
    rw [Int.cast_smul_eq_zsmul]; exact zsmul_mem hz _
  refine ⟨u • zb + w • za, add_mem (hu zb hzb) (hw za hza), ?_⟩
  calc (I.fmat x - 1) *ᵥ v = (u * a + w * b) • ((I.fmat x - 1) *ᵥ v) := by rw [huw, one_smul]
    _ = u • ((a : I.E ⊗[I.F] Af I.F) • ((b : I.E ⊗[I.F] Af I.F) • zb)) +
        w • ((b : I.E ⊗[I.F] Af I.F) • ((a : I.E ⊗[I.F] Af I.F) • za)) := by
      rw [← eb, ← ea, add_smul, mul_smul, mul_smul]
    _ = ((a * b : ℕ) : I.E ⊗[I.F] Af I.F) • (u • zb + w • za) := by
      simp only [smul_add, smul_smul, Nat.cast_mul]
      congr 1 <;> congr 1 <;> ring
variable {D : D7} (X : HidaSetting D)
theorem redKerOne_of (h0 : RedKerP X 0) (h1 : RedKerP X 1) : RedKerOne X := by
  intro x hx hg
  have hc : Nat.Coprime (D.host.g 0) (D.host.g 1) :=
    (Nat.coprime_primes (D.host.g_prime 0) (D.host.g_prime 1)).2 D.host.g_ne
  have hk : ∀ k : Fin 2, x ∈ X.B.I.Kg (D.host.g k) := fun k => by
    fin_cases k
    · exact h0 x hx fun v => by simpa using hg ⟨0, v⟩
    · exact h1 x hx fun v => by simpa using hg ⟨1, v⟩
  rw [X.g_eq]
  exact Kg_inter X.B.I hc (hk 0) (hk 1)
end RedKerOnePf
section FinalP
variable {D : D7} (X : HidaSetting D)
def allRowsOfP (ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ) (h0 : RedKerP X 0) (h1 : RedKerP X 1)
    (hO : EtOne X ψ₀) (hL : RowsLab X) : AllRows D :=
  allRowsOfK X ψ₀ (redKerOne_of X h0 h1) hO hL
end FinalP
end Formalism.L2.SG.AllRowsOf


