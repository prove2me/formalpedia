-- Prove2me | Definitions.hex_c5.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_SigmaSigmaOfGood
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_SigmaSigmaOfGood
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T04:35:12.954756+00:00
-- url     : https://prove2.me/theorems/c5acb0c4-39ff-5b9c-8320-aa4eda564711
-- title:
--   Sigma Sigma Of Good
-- statement:
--   Definitions and structural lemmas for Sigma Sigma Of Good, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FourierCompactness/SigmaSigmaOfGood.lean

import Definitions.hex_34.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_DoubledGroupTopologicalProperties
import Definitions.hex_1f.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_CountableRationalPointsDoubled
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_6f.hex_27.Thm_Formalism_HC_HostRaw_conj_mul_conj
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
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
import Theorems.hex_3d.hex_a9.Thm_SiegelEisensteinSeries_Grp_frame_adelic
import Theorems.hex_b0.hex_99.Thm_SiegelEisensteinSeries_Grp_map_cA_mul
import Theorems.hex_02.hex_b0.Thm_SiegelEisensteinSeries_Grp_matrix_eq_frame_conjugate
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl SiegelEisensteinSeries.Grp
namespace PositivityTheory.SiegelWeilFormula.kfour
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
def nM (β : Matrix (Fin n) (Fin n) (AE F E)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (AE F E) := Matrix.fromBlocks 1 β 0 1
theorem nM_mul (β γ : Matrix (Fin n) (Fin n) (AE F E)) : nM β * nM γ = nM (β + γ) := by
  simp [nM, Matrix.fromBlocks_multiply, add_comm]
theorem nM_zero : nM (0 : Matrix (Fin n) (Fin n) (AE F E)) = 1 := by
  simp [nM, Matrix.fromBlocks_one]
variable (σ n) in

def nCond (ε : ℤˣ) : AddSubgroup (Matrix (Fin n) (Fin n) (AE F E)) where
  carrier := {β | βᵀ = -((((ε : ℤ) : AE F E)) • β.map (cA σ))}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.transpose_add, ha, hb, Matrix.map_add _ (map_add _), smul_add, neg_add]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.transpose_neg, ha, Matrix.map_neg _ (map_neg _), smul_neg]
def FrameEq (σ : E →ₐ[F] E) (Y : Spc F E n) (b : GL (Fin n ⊕ Fin n) E) (ε : ℤˣ) : Prop :=
  b.1ᵀ * dbl Y.J * b.1.map σ = Matrix.fromBlocks 0 1 (((ε : ℤ) : E) • 1) 0
def nU (b : GL (Fin n ⊕ Fin n) E) (β : Matrix (Fin n) (Fin n) (AE F E)) : GL (Fin n ⊕ Fin n) (AE F E) where
  val := incM F b.1 * nM β * incM F (b⁻¹).1
  inv := incM F b.1 * nM (-β) * incM F (b⁻¹).1
  val_inv := (conj_mul_conj b _ _).trans (by rw [nM_mul, add_neg_cancel, nM_zero, Matrix.mul_one, incM_mul_inv])
  inv_val := (conj_mul_conj b _ _).trans (by rw [nM_mul, neg_add_cancel, nM_zero, Matrix.mul_one, incM_mul_inv])
omit [NumberField E] in
theorem inclR_int (z : ℤ) : inclR (F := F) (AF F) ((z : ℤ) : E) = ((z : ℤ) : AE F E) := map_intCast _ z
omit [NumberField E] in

theorem nM_form (e : AE F E) (β : Matrix (Fin n) (Fin n) (AE F E)) :
    (nM β)ᵀ * Matrix.fromBlocks 0 1 (e • 1) 0 * (nM β).map (cA σ) =
      Matrix.fromBlocks 0 1 (e • 1) (e • β.map (cA σ) + βᵀ) := by
  simp only [nM, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero, Matrix.fromBlocks_map,
    Matrix.fromBlocks_multiply]
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)]
  congr 1 <;> simp
theorem frameEq_adelic {b : GL (Fin n ⊕ Fin n) E} {ε : ℤˣ} (hb : FrameEq σ Y b ε) :
    (incM F b.1)ᵀ * dbl (incM F Y.J) * (incM F b.1).map (cA σ) =
      Matrix.fromBlocks 0 1 ((((ε : ℤ) : AE F E)) • 1) 0 := by
  rw [frame_adelic (F := F) hb, inclR_int]
theorem nU_mem {b : GL (Fin n ⊕ Fin n) E} {ε : ℤˣ} (hσ : ∀ a, σ (σ a) = a) (hb : FrameEq σ Y b ε)
    {β : Matrix (Fin n) (Fin n) (AE F E)} (hβ : β ∈ nCond σ n ε) : nU b β ∈ UG (cA σ) (dbl (incM F Y.J)) := by
  have hF := frameEq_adelic (F := F) hb
  have h1 : (incM F (b⁻¹).1)ᵀ * (incM F b.1)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, incM_mul_inv, Matrix.transpose_one]
  have h2 : (incM F b.1).map (cA σ) * (incM F (b⁻¹).1).map (cA σ) = 1 := by
    rw [← map_cA_mul, incM_mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have hβ' : βᵀ = -((((ε : ℤ) : AE F E)) • β.map (cA σ)) := hβ
  have hN : (nM β)ᵀ * Matrix.fromBlocks 0 1 ((((ε : ℤ) : AE F E)) • 1) 0 * (nM β).map (cA σ) =
      Matrix.fromBlocks 0 1 ((((ε : ℤ) : AE F E)) • 1) 0 := by
    rw [nM_form, hβ', add_neg_cancel]
  show (incM F b.1 * nM β * incM F (b⁻¹).1)ᵀ * dbl (incM F Y.J) *
    (incM F b.1 * nM β * incM F (b⁻¹).1).map (cA σ) = dbl (incM F Y.J)
  rw [map_cA_mul, map_cA_mul, Matrix.transpose_mul, Matrix.transpose_mul]
  calc (incM F (b⁻¹).1)ᵀ * ((nM β)ᵀ * (incM F b.1)ᵀ) * dbl (incM F Y.J) *
        ((incM F b.1).map (cA σ) * (nM β).map (cA σ) * (incM F (b⁻¹).1).map (cA σ))
      = (incM F (b⁻¹).1)ᵀ * ((nM β)ᵀ * ((incM F b.1)ᵀ * dbl (incM F Y.J) * (incM F b.1).map (cA σ)) *
          (nM β).map (cA σ)) * (incM F (b⁻¹).1).map (cA σ) := by simp only [Matrix.mul_assoc]
    _ = (incM F (b⁻¹).1)ᵀ * ((incM F b.1)ᵀ * dbl (incM F Y.J) * (incM F b.1).map (cA σ)) *
          (incM F (b⁻¹).1).map (cA σ) := by rw [hF, hN]
    _ = ((incM F (b⁻¹).1)ᵀ * (incM F b.1)ᵀ) * dbl (incM F Y.J) *
          ((incM F b.1).map (cA σ) * (incM F (b⁻¹).1).map (cA σ)) := by simp only [Matrix.mul_assoc]
    _ = dbl (incM F Y.J) := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
variable (σ Y) in

def nbE (b : GL (Fin n ⊕ Fin n) E) (β : nA σ Y b) : G2 σ Y := by
  classical
  exact if h : nU b β.1 ∈ UG (cA σ) (dbl (incM F Y.J)) then ⟨nU b β.1, h⟩ else 1
theorem inFrame_nU {b : GL (Fin n ⊕ Fin n) E} (β : Matrix (Fin n) (Fin n) (AE F E))
    (h : nU b β ∈ UG (cA σ) (dbl (incM F Y.J))) : inFrame (σ := σ) (Y := Y) b ⟨nU b β, h⟩ = nM β := by
  show incM F (b⁻¹).1 * (incM F b.1 * nM β * incM F (b⁻¹).1) * incM F b.1 = nM β
  simp only [Matrix.mul_assoc]
  rw [incM_inv_mul, Matrix.mul_one, ← Matrix.mul_assoc, incM_inv_mul, Matrix.one_mul]
theorem cond_of_inFrame {b : GL (Fin n ⊕ Fin n) E} {ε : ℤˣ} (hb : FrameEq σ Y b ε) (x : G2 σ Y)
    (β : Matrix (Fin n) (Fin n) (AE F E)) (hx : inFrame b x = nM β) : β ∈ nCond σ n ε := by
  have hF := frameEq_adelic (F := F) hb
  have hU : (mat2 x)ᵀ * dbl (incM F Y.J) * (mat2 x).map (cA σ) = dbl (incM F Y.J) := x.2
  rw [matrix_eq_frame_conjugate b x, hx] at hU
  have h1 : (incM F b.1)ᵀ * (incM F (b⁻¹).1)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, incM_inv_mul, Matrix.transpose_one]
  have h2 : (incM F (b⁻¹).1).map (cA σ) * (incM F b.1).map (cA σ) = 1 := by
    rw [← map_cA_mul, incM_inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have hN : (nM β)ᵀ * Matrix.fromBlocks 0 1 ((((ε : ℤ) : AE F E)) • 1) 0 * (nM β).map (cA σ) =
      Matrix.fromBlocks 0 1 ((((ε : ℤ) : AE F E)) • 1) 0 := by
    rw [← hF]
    conv_rhs => rw [← hU]
    rw [map_cA_mul, map_cA_mul, Matrix.transpose_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [h2, Matrix.mul_one, ← Matrix.mul_assoc (incM F b.1)ᵀ (incM F (b⁻¹).1)ᵀ, h1, Matrix.one_mul]
  rw [nM_form] at hN
  have h3 := (Matrix.fromBlocks_inj.1 hN).2.2.2
  show βᵀ = -((((ε : ℤ) : AE F E)) • β.map (cA σ))
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact h3
theorem mem_nA_iff {b : GL (Fin n ⊕ Fin n) E} {ε : ℤˣ} (hσ : ∀ a, σ (σ a) = a) (hb : FrameEq σ Y b ε)
    (β : Matrix (Fin n) (Fin n) (AE F E)) : β ∈ nA σ Y b ↔ β ∈ nCond σ n ε := by
  constructor
  · intro h
    refine (AddSubgroup.closure_le (nCond σ n ε)).2 ?_ h
    rintro γ ⟨x, hx⟩
    exact cond_of_inFrame hb x γ hx
  · intro h
    exact AddSubgroup.subset_closure ⟨⟨nU b β, nU_mem hσ hb h⟩, inFrame_nU β _⟩
theorem nbE_mem {b : GL (Fin n ⊕ Fin n) E} (hσ : ∀ a, σ (σ a) = a) (hb : IsFrame2 σ Y b) (β : nA σ Y b) :
    nU b β.1 ∈ UG (cA σ) (dbl (incM F Y.J)) := by
  obtain ⟨⟨ε, hε⟩, -⟩ := hb
  exact nU_mem hσ hε ((mem_nA_iff hσ hε β.1).1 β.2)
variable (σ Y) in

def nRat (b : GL (Fin n ⊕ Fin n) E) : AddSubgroup (nA σ Y b) where
  carrier := {β | ∃ T, β.1 = incM F T}
  add_mem' := by
    rintro a c ⟨T, hT⟩ ⟨T', hT'⟩
    exact ⟨T + T', by rw [incM_add, ← hT, ← hT']; rfl⟩
  zero_mem' := ⟨0, by rw [incM_zero]; rfl⟩
  neg_mem' := by
    rintro a ⟨T, hT⟩
    exact ⟨-T, by rw [incM_neg, ← hT]; rfl⟩
theorem mem_nF_iff {b : GL (Fin n ⊕ Fin n) E} (β : nA σ Y b) : β ∈ nF σ Y b ↔ ∃ T, β.1 = incM F T := by
  constructor
  · intro h
    exact (AddSubgroup.closure_le (nRat σ Y b)).2 (fun γ hγ => hγ) h
  · intro h
    exact AddSubgroup.subset_closure h
def nFtoRat {b : GL (Fin n ⊕ Fin n) E} (γ : nF σ Y b) : ratMx F E n n :=
  ⟨γ.1.1, mem_ratMx.2 (((mem_nF_iff γ.1).1 γ.2).elim fun T hT => ⟨T, hT.symm⟩)⟩
theorem nFtoRat_injective {b : GL (Fin n ⊕ Fin n) E} : Function.Injective (nFtoRat (σ := σ) (Y := Y) (b := b)) :=
  fun a c h => by
    have h1 : a.1.1 = c.1.1 := congrArg (fun r : ratMx F E n n => (r : Mx F E n n)) h
    exact Subtype.ext (Subtype.ext h1)
instance nF_discrete {b : GL (Fin n ⊕ Fin n) E} : DiscreteTopology (nF σ Y b) :=
  DiscreteTopology.of_continuous_injective
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) nFtoRat_injective
instance nF_countable {b : GL (Fin n ⊕ Fin n) E} : Countable (nF σ Y b) := nFtoRat_injective.countable
def prj (σ : E →ₐ[F] E) (ε : ℤˣ) (x : Matrix (Fin n) (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E) :=
  inclR (F := F) (AF F) (2⁻¹ : E) • (x - (((ε : ℤ) : AE F E)) • (x.map (cA σ))ᵀ)
end PositivityTheory.SiegelWeilFormula.kfour
end


