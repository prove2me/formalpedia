-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GodementH.key_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:11:38.472762+00:00
-- url     : https://prove2.me/submissions/34259dba-d7af-4eec-9564-0ab8b4eec31b

import Mathlib
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Definitions.hex_e6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbBar
import Definitions.hex_56.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegersBoundedEmbeddingsCountStatement
import Definitions.hex_e9.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenominatorBoundByHeightStatement
import Definitions.hex_01.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticIntegralCoefficientsBoundStatement
import Definitions.hex_c6.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableHeightPowOfPolynomialCountStatement
import Definitions.hex_9e.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftInvertibleExistsNonzeroMinorStatement
import Definitions.hex_51.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PluckerMinorsDetermineColumnSpaceStatement
import Definitions.hex_de.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceMinorHeightBoundStatement
import Definitions.hex_40.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMinorHeightBoundStatement
import Definitions.hex_ac.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardCompactEntriesIntegralStatement
import Definitions.hex_e7.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalNormFinitePlaceBoundStatement
import Definitions.hex_9f.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalNormInfinitePlaceBoundStatement
import Definitions.hex_3f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinSeriesConvergent
import Theorems.hex_01.hex_09.Thm_GlobalTheory_CompanionTheory_GodementH_absE_mul_vecHt_le
import Theorems.hex_17.hex_d7.Thm_GlobalTheory_CompanionTheory_GodementH_mnr_mul_det
import Theorems.hex_80.hex_bf.Thm_GlobalTheory_CompanionTheory_GodementH_frame_identity
import Theorems.hex_de.hex_63.Thm_GlobalTheory_CompanionTheory_GodementH_exists_widePullback_of_iteratedLine
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5f.hex_75.Thm_GlobalTheory_AdelicU_finite_mulSupport_htFin
import Theorems.hex_2e.hex_0c.Thm_GlobalTheory_AdelicU_heightGL_inv
import Theorems.hex_b5.hex_e1.Thm_GlobalTheory_AdelicU_heightGL_mul_le
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_ca.hex_41.Thm_GlobalTheory_Doubling_absE_inclR
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ab.hex_ca.Thm_GlobalTheory_T_archimedean_minor_height_bound
import Theorems.hex_e1.hex_67.Thm_GlobalTheory_T_finite_place_minor_height_bound
import Theorems.hex_23.hex_79.Thm_GlobalTheory_T_standard_compact_entries_integral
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
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
open GlobalTheory.CompanionTheory.GodementH
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementH
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
namespace GlobalTheory.CompanionTheory.GodementH
theorem _root_.solution (hcm : IsCMExt F E σ) {B : Base F E} {b : GL (Ix n) E} {K : Subgroup (G2 σ Y)} {a : G2 σ Y → ℝ}
    (h0 : ∃ t₀ : GL (Fin n) E, b.1.toCols₁ = (diagCols (Fin n) : Matrix (Ix n) (Fin n) E) * (t₀.1 : Matrix (Fin n) (Fin n) E))
    (hK : IsStdK (σ := σ) (Y := Y) B b K) (ha : IsHgt K a) :
    ∃ C : ℝ≥0, ∀ (γ : G2 σ Y) (g : GL (Ix n) E),
      Matrix.GeneralLinearGroup.map (n := Ix n) (inclR (F := F) (E := E) (AF F)) g = γ.1 →
      ∀ f₀ : Fin n → Ix n, mnr (pl b g) f₀ ≠ 0 → ∀ x : G2 σ Y,
      a (γ * x) * (vecHt σ (fun f => mnr (pl b g) f / mnr (pl b g) f₀) : ℝ) ≤ C * (ht2 x : ℝ) ^ (2 * n) := by
  obtain ⟨t₀, h0⟩ := h0
  set bA := Matrix.GeneralLinearGroup.map (n := Ix n) (inclR (F := F) (E := E) (AF F)) b with hbA
  refine ⟨(n.factorial : ℝ≥0) ^ (2 * Fintype.card (InfinitePlace F)) * (heightGL F bA ^ 2) ^ (2 * n), ?_⟩
  intro γ g hγ f₀ hf₀ x
  obtain ⟨p, t, hp, k, hk, hy⟩ := ha.iwa (γ * x)
  have hval : a (γ * x) = absE F E (Matrix.GeneralLinearGroup.det t) := by rw [hy]; exact ha.val p t hp k hk
  set M := pl b g with hM
  set u : (Fin n → Ix n) → E := fun f => mnr M f / mnr M f₀ with hu
  have hu1 : u f₀ = 1 := div_self hf₀
  let c : Eˣ := Matrix.GeneralLinearGroup.det t₀ * Units.mk0 (mnr M f₀) hf₀
  let δ : (AE F E)ˣ := Matrix.GeneralLinearGroup.det t * Units.map (inclR (F := F) (AF F)).toMonoidHom c
  let X : GL (Ix n) (AE F E) := bA⁻¹ * x.1 * bA
  have hX : X.1 = inFrame b x := by
    have : (bA⁻¹).1 = incM F (b⁻¹).1 := by
      have : bA⁻¹ = Matrix.GeneralLinearGroup.map (n := Ix n) (inclR (F := F) (E := E) (AF F)) b⁻¹ := by rw [map_inv]
      rw [this]; rfl
    change (bA⁻¹).1 * x.1.1 * bA.1 = _
    rw [this]; rfl
  let κ := inFrame b k⁻¹
  let z : (Fin n → Ix n) → AE F E := fun f => ((X.1 * κ).submatrix f Sum.inl).det
  have hz : ∀ f, z f = inclR (F := F) (AF F) (u f) * δ.1 := by
    intro f
    have hid := frame_identity h0 hγ hp hy
    have e1 : z f = mnr ((inFrame b x * inFrame b k⁻¹).submatrix id Sum.inl) f := by
      change ((X.1 * κ).submatrix f Sum.inl).det = _
      rw [hX]; rfl
    have e2 : mnr (incM F M) f = inclR (F := F) (AF F) (mnr M f) := by
      rw [mnr, mnr, RingHom.map_det]; rfl
    have e3 : (t.1 * incM F t₀.1).det = (Matrix.GeneralLinearGroup.det t).1 * inclR (F := F) (AF F) t₀.1.det := by
      rw [Matrix.det_mul, incM, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
    rw [e1, ← hid, mnr_mul_det, e2, e3]
    have e4 : mnr M f = u f * mnr M f₀ := by
      simp only [hu]; field_simp
    change _ = _ * ((Matrix.GeneralLinearGroup.det t).1 * inclR (F := F) (AF F) (t₀.1.det * mnr M f₀))
    rw [e4, map_mul, map_mul]
    ring
  have hδ : absE F E δ = absE F E (Matrix.GeneralLinearGroup.det t) := by
    simp only [δ, map_mul]
    rw [GlobalTheory.Doubling.absE_inclR, mul_one]
  have hmain := absE_mul_vecHt_le hcm B.emb hu1 δ z hz
    (fun w => (n.factorial : ℝ≥0) * htInf F w (Formalism.UG.bc (compInf F E w) X) ^ n)
    (fun v => htFin F v (Formalism.UG.bc (compFin F E v) X) ^ n)
    ((finite_mulSupport_htFin F X).subset (Function.mulSupport_pow _ _))
    (fun w f => GlobalTheory.T.archimedean_minor_height_bound F E n (Ix n) w (B.emb w) X κ (((hK k⁻¹).1 (inv_mem hk)).1 w) f Sum.inl)
    (fun v f => GlobalTheory.T.finite_place_minor_height_bound F E n (Ix n) v X κ (fun i j => GlobalTheory.T.standard_compact_entries_integral F E σ n Y B b K hK _ (inv_mem hk) v i j) f Sum.inl)
  rw [hδ] at hmain
  have hprod : (∏ w, ((n.factorial : ℝ≥0) * htInf F w (Formalism.UG.bc (compInf F E w) X) ^ n) ^ 2) *
      ∏ᶠ v, (htFin F v (Formalism.UG.bc (compFin F E v) X) ^ n) ^ 2 =
      (n.factorial : ℝ≥0) ^ (2 * Fintype.card (InfinitePlace F)) * heightGL F X ^ (2 * n) := by
    have h1 : ∏ᶠ v, (htFin F v (Formalism.UG.bc (compFin F E v) X) ^ n) ^ 2 =
        (∏ᶠ v, htFin F v (Formalism.UG.bc (compFin F E v) X)) ^ (2 * n) := by
      rw [finprod_pow (finite_mulSupport_htFin F X)]
      simp only [← pow_mul, mul_comm]
    rw [exists_widePullback_of_iteratedLine, h1, heightGL, mul_pow]
    ring
  have hX2 : heightGL F X ≤ heightGL F bA ^ 2 * ht2 x := by
    calc heightGL F X ≤ heightGL F (bA⁻¹ * x.1) * heightGL F bA := heightGL_mul_le F _ _
      _ ≤ heightGL F bA⁻¹ * heightGL F x.1 * heightGL F bA := mul_le_mul_left (heightGL_mul_le F _ _) _
      _ = _ := by rw [heightGL_inv, ht2]; ring
  have hfin : absE F E (Matrix.GeneralLinearGroup.det t) * vecHt σ u ≤
      (n.factorial : ℝ≥0) ^ (2 * Fintype.card (InfinitePlace F)) * (heightGL F bA ^ 2) ^ (2 * n) * ht2 x ^ (2 * n) := by
    refine hmain.trans ?_
    rw [hprod, mul_assoc, ← mul_pow]
    exact mul_le_mul_right (pow_le_pow_left' hX2 _) _
  rw [hval]
  exact_mod_cast hfin
end GlobalTheory.CompanionTheory.GodementH
