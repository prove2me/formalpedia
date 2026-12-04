-- Prove2me | Definitions.hex_52.hex_0b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_BlockTriangularFrames_SiegelParabolicEqStabiliserCols
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_BlockTriangularFrames_SiegelParabolicEqStabiliserCols
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T12:48:51.372818+00:00
-- url     : https://prove2.me/theorems/520be6bf-3231-5638-ab24-7f9ddc547b88
-- title:
--   Siegel Parabolic Eq Stabiliser Cols
-- statement:
--   Definitions and structural lemmas for Siegel Parabolic Eq Stabiliser Cols, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/EisensteinSeriesG2/BlockTriangularFrames/SiegelParabolicEqStabiliserCols.lean

import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_6f.hex_27.Thm_Formalism_HC_HostRaw_conj_mul_conj
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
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
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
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
namespace SiegelEisensteinSeries.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
section Matrix
variable {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R] {b : m → ℕ}
def blkDiag (b : m → ℕ) (M : Matrix m m R) : Matrix m m R := fun i j => if b i = b j then M i j else 0
theorem blkDiag_one : blkDiag b (1 : Matrix m m R) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [blkDiag]
  · simp [blkDiag, Matrix.one_apply_ne h]
theorem blkDiag_mul {M N : Matrix m m R} (hM : M.BlockTriangular b) (hN : N.BlockTriangular b) :
    blkDiag b (M * N) = blkDiag b M * blkDiag b N := by
  ext i j
  simp only [blkDiag, Matrix.mul_apply]
  by_cases h : b i = b j
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hik : b i = b k
    · rw [if_pos hik, if_pos (hik ▸ h)]
    · rw [if_neg hik, zero_mul]
      rcases lt_or_gt_of_ne hik with hlt | hgt
      · rw [hN (show b j < b k from h ▸ hlt), mul_zero]
      · rw [hM hgt, zero_mul]
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : b i = b k
    · rw [if_pos hik, if_neg (fun hkj => h (hik.trans hkj)), mul_zero]
    · rw [if_neg hik, zero_mul]
theorem uniCond_iff (M : Matrix m m R) :
    (∀ i j, b j ≤ b i → M i j = (1 : Matrix m m R) i j) ↔ M.BlockTriangular b ∧ blkDiag b M = 1 := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, ?_⟩
    · rw [h i j hij.le, Matrix.one_apply_ne (fun e => (e ▸ hij).false)]
    · ext i j
      simp only [blkDiag]
      split_ifs with hij
      · exact h i j hij.ge
      · rw [Matrix.one_apply_ne (fun e => hij (by rw [e]))]
  · rintro ⟨hM, hD⟩ i j hij
    rcases hij.lt_or_eq with hlt | heq
    · rw [hM hlt, Matrix.one_apply_ne (fun e => (e ▸ hlt).false)]
    · have := congrFun (congrFun hD i) j
      simp only [blkDiag, if_pos heq.symm] at this
      exact this
end Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n}
theorem incM_mul_inv (b : GL (Fin n ⊕ Fin n) E) : incM F b.1 * incM F (b⁻¹).1 = 1 := by
  simp only [incM]
  rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
theorem incM_inv_mul (b : GL (Fin n ⊕ Fin n) E) : incM F (b⁻¹).1 * incM F b.1 = 1 := by
  simp only [incM]
  rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
theorem inFrame_mul (b : GL (Fin n ⊕ Fin n) E) (x y : G2 σ Y) : inFrame b (x * y) = inFrame b x * inFrame b y := by
  unfold inFrame
  rw [show mat2 (x * y) = mat2 x * mat2 y from rfl]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (incM F b.1) (incM F (b⁻¹).1), incM_mul_inv, Matrix.one_mul]
theorem inFrame_one (b : GL (Fin n ⊕ Fin n) E) : inFrame (σ := σ) (Y := Y) b 1 = 1 := by
  unfold inFrame
  rw [show mat2 (1 : G2 σ Y) = 1 from rfl, Matrix.mul_one, incM_inv_mul]
theorem inFrame_inv_mul (b : GL (Fin n ⊕ Fin n) E) (x : G2 σ Y) : inFrame b x⁻¹ * inFrame b x = 1 := by
  rw [← inFrame_mul, inv_mul_cancel, inFrame_one]
theorem blockTriangular_inFrame_inv (b : GL (Fin n ⊕ Fin n) E) {β : Type*} [LinearOrder β] {lv : Fin n ⊕ Fin n → β}
    {x : G2 σ Y} (hx : (inFrame b x).BlockTriangular lv) : (inFrame b x⁻¹).BlockTriangular lv := by
  let _ : Invertible (inFrame b x) := invertibleOfLeftInverse _ _ (inFrame_inv_mul b x)
  have := Matrix.blockTriangular_inv_of_blockTriangular hx
  rwa [Matrix.inv_eq_left_inv (inFrame_inv_mul b x)] at this
def below (S : Finset (Fin n)) (i : Fin n) : ℕ := (S.filter (· < i)).card
def lev (S : Finset (Fin n)) : Fin n ⊕ Fin n → ℕ
  | Sum.inl i => below S i
  | Sum.inr i => 2 * S.card - below S i
variable (σ Y) in

def parS (b : GL (Fin n ⊕ Fin n) E) (S : Finset (Fin n)) : Subgroup (G2 σ Y) where
  carrier := {g | (inFrame b g).BlockTriangular (lev S)}
  mul_mem' := fun {x y} hx hy => by
    simp only [Set.mem_ofPred_eq, inFrame_mul] at *
    exact hx.mul hy
  one_mem' := by
    simp only [Set.mem_ofPred_eq, inFrame_one]
    exact Matrix.blockTriangular_one
  inv_mem' := fun {x} hx => blockTriangular_inFrame_inv b hx
variable (σ Y) in

def uniS (b : GL (Fin n ⊕ Fin n) E) (S : Finset (Fin n)) : Subgroup (G2 σ Y) where
  carrier := {g | ∀ i j, lev S j ≤ lev S i → inFrame b g i j = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (AE F E)) i j}
  mul_mem' := fun {x y} hx hy => by
    simp only [Set.mem_ofPred_eq, uniCond_iff, inFrame_mul] at *
    exact ⟨hx.1.mul hy.1, by rw [blkDiag_mul hx.1 hy.1, hx.2, hy.2, Matrix.one_mul]⟩
  one_mem' := by
    simp [inFrame_one]
  inv_mem' := fun {x} hx => by
    simp only [Set.mem_ofPred_eq, uniCond_iff] at *
    have h1 := blockTriangular_inFrame_inv b hx.1
    refine ⟨h1, ?_⟩
    have := blkDiag_mul h1 hx.1
    rw [inFrame_inv_mul, blkDiag_one, hx.2, Matrix.mul_one] at this
    exact this.symm
section Siegel
variable {R : Type*} [CommRing R]
def iota1 (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n) R :=
  Matrix.of fun r c => if r = Sum.inl c then 1 else 0
end Siegel
def siegelS (hn : 0 < n) : Finset (Fin n) := {⟨n - 1, by omega⟩}
theorem below_siegelS (hn : 0 < n) (i : Fin n) : below (siegelS hn) i = 0 := by
  unfold below siegelS
  rw [Finset.filter_singleton, if_neg]
  · rfl
  · simp only [Fin.lt_def]
    omega
theorem lev_siegelS_inl (hn : 0 < n) (i : Fin n) : lev (siegelS hn) (Sum.inl i) = 0 := below_siegelS hn i
theorem lev_siegelS_inr (hn : 0 < n) (i : Fin n) : lev (siegelS hn) (Sum.inr i) = 2 := by
  show 2 * (siegelS hn).card - below (siegelS hn) i = 2
  rw [below_siegelS]
  simp [siegelS]
abbrev glA (t0 : GL (Fin n) E) : GL (Fin n) (AE F E) := Matrix.GeneralLinearGroup.map (inclR (F := F) (E := E) (AF F)) t0
structure IsHS (b : GL (Fin n ⊕ Fin n) E) (S : Finset (Fin n)) (K : Subgroup (G2 σ Y)) (H : G2 σ Y → Fin S.card → ℝ) :
    Prop where
  iwa : ∀ x : G2 σ Y, ∃ p ∈ parS σ Y b S, ∃ k ∈ K, x = p * k
  val : ∀ p ∈ parS σ Y b S, ∀ k ∈ K, ∀ (ℓ : Fin S.card) (u : (AE F E)ˣ),
    (u : AE F E) = ((inFrame b p).toSquareBlock (lev S) (ℓ : ℕ)).det → H (p * k) ℓ = Real.log (absE F E u)
def siegelLevelZeroEquiv (hn : 0 < n) : Fin n ≃ {a : Fin n ⊕ Fin n // lev (siegelS hn) a = 0} where
  toFun i := ⟨Sum.inl i, lev_siegelS_inl hn i⟩
  invFun a := Sum.elim id (fun _ => ⟨0, hn⟩) a.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨a | a, h⟩
    · rfl
    · rw [lev_siegelS_inr] at h
      exact absurd h (by norm_num)
open scoped Classical in
variable (F) in

def archInf : ℝ →+* InfiniteAdeleRing F :=
  RingHom.pi fun v => if h : v.IsReal then (InfinitePlace.Completion.ringEquivRealOfIsReal h).symm.toRingHom
    else (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (InfinitePlace.not_isReal_iff_isComplex.1 h)).symm.toRingHom.comp Complex.ofRealHom
variable (F) in

def archA (r : ℝ) : AF F := ((archInf F r, 1) : InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F)
theorem archA_mul (r s : ℝ) : archA F (r * s) = archA F r * archA F s :=
  Prod.ext (map_mul (archInf F) r s) (mul_one 1).symm
theorem archA_one : archA F 1 = 1 :=
  Prod.ext (map_one (archInf F)) rfl
def scl (S : Finset (Fin n)) (t : Fin S.card → ℝ) : Fin n ⊕ Fin n → ℝ
  | Sum.inl i => if h : below S i < S.card then Real.exp (t ⟨below S i, h⟩) else 1
  | Sum.inr i => if h : below S i < S.card then Real.exp (-t ⟨below S i, h⟩) else 1
theorem scl_mul_neg (S : Finset (Fin n)) (t : Fin S.card → ℝ) (i : Fin n ⊕ Fin n) : scl S t i * scl S (-t) i = 1 := by
  rcases i with i | i <;> simp only [scl, Pi.neg_apply, neg_neg] <;> split_ifs <;> simp [← Real.exp_add]
variable (F E) in

def aDiag (S : Finset (Fin n)) (t : Fin S.card → ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (AE F E) :=
  Matrix.diagonal fun i => algebraMap (AF F) (AE F E) (archA F (scl S t i))
theorem aDiag_mul_neg (S : Finset (Fin n)) (t : Fin S.card → ℝ) : aDiag F E S t * aDiag F E S (-t) = 1 := by
  simp only [aDiag, Matrix.diagonal_mul_diagonal, ← map_mul, ← archA_mul, scl_mul_neg, archA_one, map_one,
    Matrix.diagonal_one]
theorem aDiag_neg_mul (S : Finset (Fin n)) (t : Fin S.card → ℝ) : aDiag F E S (-t) * aDiag F E S t = 1 := by
  simpa using aDiag_mul_neg (F := F) (E := E) S (-t)
theorem conj_mul_conj (b : GL (Fin n ⊕ Fin n) E) (X Z : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (AE F E)) :
    incM F b.1 * X * incM F (b⁻¹).1 * (incM F b.1 * Z * incM F (b⁻¹).1) = incM F b.1 * (X * Z) * incM F (b⁻¹).1 := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (incM F (b⁻¹).1) (incM F b.1), incM_inv_mul, Matrix.one_mul]
def IsAS (b : GL (Fin n ⊕ Fin n) E) (S : Finset (Fin n)) (t : Fin S.card → ℝ) (g : G2 σ Y) : Prop :=
  inFrame b g = aDiag F E S t
variable (F) in

def aU (b : GL (Fin n ⊕ Fin n) E) (S : Finset (Fin n)) (t : Fin S.card → ℝ) : GL (Fin n ⊕ Fin n) (AE F E) where
  val := incM F b.1 * aDiag F E S t * incM F (b⁻¹).1
  inv := incM F b.1 * aDiag F E S (-t) * incM F (b⁻¹).1
  val_inv := (conj_mul_conj b _ _).trans (by rw [aDiag_mul_neg, Matrix.mul_one, incM_mul_inv])
  inv_val := (conj_mul_conj b _ _).trans (by rw [aDiag_neg_mul, Matrix.mul_one, incM_mul_inv])
variable (σ Y) in

def aS (b : GL (Fin n ⊕ Fin n) E) (S : Finset (Fin n)) (t : Fin S.card → ℝ) : G2 σ Y := by
  classical
  exact if h : aU F b S t ∈ UG (cA σ) (dbl (incM F Y.J)) then ⟨aU F b S t, h⟩ else 1
structure IsCTData (b : GL (Fin n ⊕ Fin n) E) (S : Finset (Fin n)) (μ : Measure (uniS σ Y b S))
    (D : Set (uniS σ Y b S)) : Prop where
  inv : ∀ (u : uniS σ Y b S) (A : Set (uniS σ Y b S)), MeasurableSet A → μ ((u * ·) ⁻¹' A) = μ A
  fund : IsFundamentalDomain ((rat2 σ Y).subgroupOf (uniS σ Y b S)) D μ
  vol : μ D = 1
def constTerm {b : GL (Fin n ⊕ Fin n) E} {S : Finset (Fin n)} (μ : Measure (uniS σ Y b S)) (D : Set (uniS σ Y b S))
    (φ : G2 σ Y → ℂ) (g : G2 σ Y) : ℂ :=
  ∫ u in D, φ ((u : G2 σ Y) * g) ∂μ
def conv (μ : Measure (G2 σ Y)) (h φ : G2 σ Y → ℂ) (x : G2 σ Y) : ℂ := ∫ y, h y * φ (x * y) ∂μ
end SiegelEisensteinSeries.Grp


