-- Prove2me | Definitions.hex_4a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CompactUnitaryCasimirInverseTopDegreeBound
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_CompactUnitaryCasimirInverseTopDegreeBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:13:45.079296+00:00
-- url     : https://prove2.me/theorems/4acd85d0-d723-576a-a31b-6038d3caab66
-- title:
--   Compact Unitary Casimir Inverse Top Degree Bound
-- statement:
--   Definitions and structural lemmas for Compact Unitary Casimir Inverse Top Degree Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CompactUnitaryCasimirInverseTopDegreeBound.lean

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTypeAllAddOfEquiv
import Definitions.hex_c0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddHsConjLe
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_6f.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefBoundOfCasselmanWallach
import Definitions.hex_7a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimensionalPolyV
import Definitions.hex_d7.hex_04.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContDiffMatrixRightInvariantDerivative
import Definitions.hex_b5.hex_72.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CompactUnitaryCoordFunMulEqSum
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_7f.hex_fb.Thm_Formalism_IndefR_FWT_RhoIs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c3.hex_61.Thm_Formalism_REAL_compact_integration_by_parts
import Theorems.hex_e0.hex_a7.Thm_Formalism_REAL_group_exponential_facts
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e3.hex_64.Thm_GlobalTheory_KFourier_continuous_of_mem
import Theorems.hex_1d.hex_0d.Thm_GlobalTheory_KFourier_lowV_le
import Theorems.hex_af.hex_8c.Thm_GlobalTheory_KFourier_rder_cons
import Theorems.hex_e4.hex_01.Thm_GlobalTheory_KFourier_rder_mem_and_hasDerivAt
import Theorems.hex_ef.hex_2d.Thm_GlobalTheory_KFourier_rder_nil
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_e4.hex_24.Thm_GlobalTheory_TypeSum_HasTypeAll_add
import Theorems.hex_9f.hex_79.Thm_GlobalTheory_TypeSum_IsAvg_add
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.KFourier.rder_nil
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KFourier MeasureTheory
noncomputable section
namespace GlobalTheory.KFourier
open MeasureTheory
variable {n : ℕ}
theorem casInv_expK_zero {ε : Fin n → Bool} {Y : Matrix (Fin n) (Fin n) ℂ} (hY : inK ε Y) :
    expK ε Y 0 = 1 := by
  have h := group_exponential_facts n ε Y hY.1
  apply Subtype.ext
  rw [(h.2.2.2 hY).1 0, h.1]
  rfl
theorem casInv_integrable {ε : Fin n → Bool} {E : Type*} [NormedAddCommGroup E] {f : KG ε → E}
    (hf : Continuous f) : Integrable f (muK ε) := by
  haveI : IsFiniteMeasure (muK ε) := ⟨isCompact_univ.measure_lt_top⟩
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
theorem casInv_rder_zero (ε : Fin n → Bool) (L : List (Matrix (Fin n) (Fin n) ℂ)) :
    rder ε L (0 : KG ε → ℂ) = 0 := by
  induction L with
  | nil => rfl
  | cons Y L ih =>
    funext k
    rw [rder_cons, ih]
    simp
theorem casInv_rder_pair (ε : Fin n → Bool) (Y : Matrix (Fin n) (Fin n) ℂ) (φ : KG ε → ℂ) :
    rder ε [Y, Y] φ = rder ε [Y] (rder ε [Y] φ) := rfl
theorem casInv_rder_mem {ε : Fin n → Bool} {Y : Matrix (Fin n) (Fin n) ℂ} (hY : inK ε Y) {d : ℕ}
    {φ : KG ε → ℂ} (hφ : φ ∈ polyV ε d) : rder ε [Y] φ ∈ polyV ε d :=
  (rder_mem_and_hasDerivAt ε d φ hφ Y hY).1
theorem casInv_rder2_mem {ε : Fin n → Bool} {Y : Matrix (Fin n) (Fin n) ℂ} (hY : inK ε Y) {d : ℕ}
    {φ : KG ε → ℂ} (hφ : φ ∈ polyV ε d) : rder ε [Y, Y] φ ∈ polyV ε d := by
  rw [casInv_rder_pair]
  exact casInv_rder_mem hY (casInv_rder_mem hY hφ)
theorem casInv_rder_add {ε : Fin n → Bool} {Y : Matrix (Fin n) (Fin n) ℂ} (hY : inK ε Y) {d : ℕ}
    {φ ψ : KG ε → ℂ} (hφ : φ ∈ polyV ε d) (hψ : ψ ∈ polyV ε d) :
    rder ε [Y] (φ + ψ) = rder ε [Y] φ + rder ε [Y] ψ := by
  funext k
  exact ((rder_mem_and_hasDerivAt ε d _ (add_mem hφ hψ) Y hY).2 k).unique
    (((rder_mem_and_hasDerivAt ε d φ hφ Y hY).2 k).add ((rder_mem_and_hasDerivAt ε d ψ hψ Y hY).2 k))
theorem casInv_rder_smul {ε : Fin n → Bool} {Y : Matrix (Fin n) (Fin n) ℂ} (hY : inK ε Y) {d : ℕ}
    {φ : KG ε → ℂ} (hφ : φ ∈ polyV ε d) (c : ℂ) :
    rder ε [Y] (c • φ) = c • rder ε [Y] φ := by
  funext k
  exact ((rder_mem_and_hasDerivAt ε d _ (Submodule.smul_mem _ c hφ) Y hY).2 k).unique
    (((rder_mem_and_hasDerivAt ε d φ hφ Y hY).2 k).const_mul c)
theorem casInv_byParts {ε : Fin n → Bool} {Y : Matrix (Fin n) (Fin n) ℂ} (hY : inK ε Y) {d : ℕ}
    {a b : KG ε → ℂ} (ha : a ∈ polyV ε d) (hb : b ∈ polyV ε d) :
    ∫ k, rder ε [Y] a k * b k ∂(muK ε) = -∫ k, a k * rder ε [Y] b k ∂(muK ε) := by
  have hra := rder_mem_and_hasDerivAt ε d a ha Y hY
  have hrb := rder_mem_and_hasDerivAt ε d b hb Y hY
  have ca := continuous_of_mem ha
  have cb := continuous_of_mem hb
  have cra := continuous_of_mem hra.1
  have crb := continuous_of_mem hrb.1
  have h0 := casInv_expK_zero hY
  have key := compact_integration_by_parts n ε ℂ (fun k => a k * b k)
    (fun k => rder ε [Y] a k * b k + a k * rder ε [Y] b k) Y hY
    (ca.mul cb) ((cra.mul cb).add (ca.mul crb)) (fun k => by
      have := (hra.2 k).fun_mul (hrb.2 k)
      simpa only [h0, mul_one] using this)
  rw [integral_add (casInv_integrable (f := fun k => rder ε [Y] a k * b k) (cra.mul cb))
    (casInv_integrable (f := fun k => a k * rder ε [Y] b k) (ca.mul crb))] at key
  exact eq_neg_of_add_eq_zero_left key
end GlobalTheory.KFourier
namespace GlobalTheory.KFourier
open MeasureTheory
variable {n : ℕ}
section Lap
variable {ε : Fin n → Bool} {r : ℕ} (X : Fin r → Matrix (Fin n) (Fin n) ℂ) (hX : ∀ j, inK ε (X j))
include hX
theorem casInv_lap_mem {d : ℕ} {φ : KG ε → ℂ} (hφ : φ ∈ polyV ε d) :
    (∑ j, rder ε [X j, X j] φ) ∈ polyV ε d :=
  Submodule.sum_mem _ fun j _ => casInv_rder2_mem (hX j) hφ
theorem casInv_lap_add {d : ℕ} {φ ψ : KG ε → ℂ} (hφ : φ ∈ polyV ε d) (hψ : ψ ∈ polyV ε d) :
    (∑ j, rder ε [X j, X j] (φ + ψ)) = (∑ j, rder ε [X j, X j] φ) + ∑ j, rder ε [X j, X j] ψ := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [casInv_rder_pair, casInv_rder_pair, casInv_rder_pair, casInv_rder_add (hX j) hφ hψ,
    casInv_rder_add (hX j) (casInv_rder_mem (hX j) hφ) (casInv_rder_mem (hX j) hψ)]
theorem casInv_lap_smul {d : ℕ} {φ : KG ε → ℂ} (hφ : φ ∈ polyV ε d) (c : ℂ) :
    (∑ j, rder ε [X j, X j] (c • φ)) = c • ∑ j, rder ε [X j, X j] φ := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [casInv_rder_pair, casInv_rder_pair, casInv_rder_smul (hX j) hφ,
    casInv_rder_smul (hX j) (casInv_rder_mem (hX j) hφ)]
theorem casInv_lap_symm {d : ℕ} {a b : KG ε → ℂ} (ha : a ∈ polyV ε d) (hb : b ∈ polyV ε d) :
    ∫ k, a k * (∑ j, rder ε [X j, X j] b) k ∂(muK ε) =
      ∫ k, (∑ j, rder ε [X j, X j] a) k * b k ∂(muK ε) := by
  simp only [Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finset_sum _ (fun j _ => casInv_integrable (f := fun k => a k * rder ε [X j, X j] b k)
      ((continuous_of_mem ha).mul (continuous_of_mem (casInv_rder2_mem (hX j) hb)))),
    integral_finset_sum _ (fun j _ => casInv_integrable (f := fun k => rder ε [X j, X j] a k * b k)
      ((continuous_of_mem (casInv_rder2_mem (hX j) ha)).mul (continuous_of_mem hb)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [casInv_rder_pair, casInv_rder_pair]
  have h1 := casInv_byParts (hX j) ha (casInv_rder_mem (hX j) hb)
  have h2 := casInv_byParts (hX j) (casInv_rder_mem (hX j) ha) hb
  rw [h2, h1, neg_neg]
theorem casInv_lap_low {i : ℕ} {q : KG ε → ℂ} (hq : q ∈ lowV ε i) :
    (∑ j, rder ε [X j, X j] q) ∈ lowV ε i := by
  cases i with
  | zero =>
    rw [lowV, Submodule.mem_bot] at hq ⊢
    subst hq
    simp only [casInv_rder_zero, Finset.sum_const_zero]
  | succ d => exact casInv_lap_mem X hX hq
end Lap
end GlobalTheory.KFourier
namespace GlobalTheory.KFourier
open MeasureTheory
variable {n : ℕ}
def casInvSpace (ε : Fin n → Bool) (i : ℕ) : Submodule ℂ (KG ε → ℂ) where
  carrier := {p | p ∈ polyV ε i ∧ ∀ q ∈ lowV ε i, ∫ k, q k * p k ∂(muK ε) = 0}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨add_mem ha hb, fun q hq => ?_⟩
    have cq := continuous_of_mem (lowV_le ε i hq)
    simp only [Pi.add_apply, mul_add]
    rw [integral_add (casInv_integrable (f := fun k => q k * a k) (cq.mul (continuous_of_mem ha)))
      (casInv_integrable (f := fun k => q k * b k) (cq.mul (continuous_of_mem hb))), ha' q hq, hb' q hq,
      add_zero]
  zero_mem' := ⟨Submodule.zero_mem _, fun q _ => by simp⟩
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    refine ⟨Submodule.smul_mem _ c ha, fun q hq => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (fun k => q k * (c * a k)) = fun k => c * (q k * a k) from funext fun k => by ring,
      integral_const_mul, ha' q hq, mul_zero]
instance casInvSpace_fd (ε : Fin n → Bool) (i : ℕ) : FiniteDimensional ℂ (casInvSpace ε i) :=
  Submodule.finiteDimensional_of_le (fun _ hp => hp.1 : casInvSpace ε i ≤ polyV ε i)
def casInvOp (ε : Fin n → Bool) {r : ℕ} (X : Fin r → Matrix (Fin n) (Fin n) ℂ) (hX : ∀ j, inK ε (X j))
    (i : ℕ) : casInvSpace ε i →ₗ[ℂ] casInvSpace ε i where
  toFun p := ⟨∑ j, rder ε [X j, X j] (p : KG ε → ℂ), casInv_lap_mem X hX p.2.1, fun q hq => by
      rw [casInv_lap_symm X hX (lowV_le ε i hq) p.2.1]
      exact p.2.2 _ (casInv_lap_low X hX hq)⟩
  map_add' a b := Subtype.ext (casInv_lap_add X hX a.2.1 b.2.1)
  map_smul' c a := Subtype.ext (casInv_lap_smul X hX a.2.1 c)
end GlobalTheory.KFourier


