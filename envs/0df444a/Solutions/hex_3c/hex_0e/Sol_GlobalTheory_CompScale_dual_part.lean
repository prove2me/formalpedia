-- Prove2me | solution 1 for GlobalTheory.CompScale.dual_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T22:57:17.687613+00:00
-- url     : https://prove2.me/submissions/9da4a255-6927-42fc-b192-03cb5ec31e05

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_29.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrinciple
import Definitions.hex_db.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrbitLatticesInfFrameSpanEq
import Definitions.hex_c3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotallyPositiveOrthogonalOfTwoFlagExtendedSpacesStatement
import Definitions.hex_7a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalDecompositionLocalNondegenerateStatement
import Definitions.hex_c7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CompletionLatticeInfOrthEqOrthPartStatement
import Definitions.hex_2b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNatSmulMemOfMemSpan
import Definitions.hex_9f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasedFlagPairLatticeContainment
import Theorems.hex_ee.hex_98.Thm_GlobalTheory_CompScale_exists_nat_mul_fin
import Theorems.hex_be.hex_43.Thm_P2M_GlobalTheory_CompScale_iota_mem_O__a7cc28993a5e
import Theorems.hex_a0.hex_82.Thm_GlobalTheory_CompScale_cj_mem
import Theorems.hex_a7.hex_cc.Thm_GlobalTheory_CompScale_complement_unitary_preserves_form
import Theorems.hex_86.hex_84.Thm_GlobalTheory_CompScale_localForm_add_left
import Theorems.hex_11.hex_db.Thm_GlobalTheory_CompScale_localForm_smul_left
import Theorems.hex_48.hex_2d.Thm_GlobalTheory_CompScale_localForm_zero_left
import Theorems.hex_0a.hex_ad.Thm_GlobalTheory_CompScale_localForm_sub_left
import Theorems.hex_a7.hex_ce.Thm_P2M_GlobalTheory_CompScale_localForm_smul_right__d300a25e1420
import Theorems.hex_11.hex_de.Thm_P2M_GlobalTheory_CompScale_localForm_add_right__77712a44bfe1
import Theorems.hex_f1.hex_f4.Thm_P2M_GlobalTheory_CompScale_localForm_zero_right__3c3e10f2bffb
import Theorems.hex_c3.hex_77.Thm_GlobalTheory_CompScale_mem_of_loc
import Theorems.hex_1f.hex_39.Thm_GlobalTheory_CompScale_exists_nat_smul_mem
import Theorems.hex_74.hex_e6.Thm_GlobalTheory_CompScale_localForm_sum_left
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d4.hex_08.Thm_Formalism_HermitianLattices_Ext_L3_Cell_InI_zero
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_92.hex_aa.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_add
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_e5.hex_0d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_smul
import Theorems.hex_ee.hex_4d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_zero
import Theorems.hex_79.hex_4a.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_zero
import Theorems.hex_8c.hex_3d.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_add
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_14.hex_47.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_add
import Theorems.hex_ef.hex_d5.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_add
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_46.hex_b0.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_smul
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_fb.hex_cf.Thm_GlobalTheory_FrameSpanLat_fix_span
import Theorems.hex_1e.hex_3a.Thm_GlobalTheory_HL_Glue_exists_nat_smul_mem
import Theorems.hex_94.hex_e5.Thm_GlobalTheory_HL_StrongApprox_cj_mem
import Theorems.hex_85.hex_12.Thm_GlobalTheory_NatSmulMemOfSpan_exists_nat_smul_mem
import Theorems.hex_5f.hex_c4.Thm_GlobalTheory_NatSmulMem_exists_nat_smul_mem
import Theorems.hex_2f.hex_47.Thm_GlobalTheory_T_completion_lattice_inf_orth_eq_orth_part
import Theorems.hex_c2.hex_89.Thm_GlobalTheory_T_orthogonal_decomposition_local_nondegenerate
import Theorems.hex_52.hex_99.Thm_GlobalTheory_T_totallyPositive_orthogonal_of_two_flagExtendedSpaces
import Theorems.hex_0f.hex_7d.Thm_GlobalTheory_UnramOrder_cj_mem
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
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompScale
variable {D : D7}
set_option maxHeartbeats 2000000
namespace GlobalTheory.CompScale
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ (F : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (w : Point D.host.E (D.R.rS + 1)), ZhatOM (ZhatL F F') = ptMat w → Gval F F' ≠ 0 → ∀ (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS), Based Z FP (Tu D u) (Tu D u') F F' → (∀ p, (FP p).RelG (LocNG.theta (Z.M p))) → ∀ Λ₀ : LV D, Submodule.IsLattice D.host.E Λ₀ → ∃ c : ℕ, 0 < c ∧ ∀ Λ : LV D, Submodule.IsLattice D.host.E Λ → (∀ p, ∃ h ∈ (FP p).UW0, LocNG.img h (lattice₂ D Z.M p Λ₀) = lattice₂ D Z.M p Λ) → ∀ y ∈ orth (VS D) (Xplus F ⊔ Xplus F'), (∀ x ∈ Λ ⊓ toO (VS D) (orth (VS D) (Xplus F ⊔ Xplus F')), (VS D).hT x y ∈ Set.range (algebraMap (𝓞 D.host.E) D.host.E)) → (c : D.host.E) • y ∈ Λ := by
  intro D X Y u u' F F' w hw hG Z FP hB hR Λ₀ h0
  set U := Xplus F ⊔ Xplus F' with hU
  have memW : ∀ x, x ∈ orth (VS D) U ↔ ∀ v ∈ U, (VS D).hT v x = 0 := fun x => by
    simp only [orth, Submodule.mem_iInf, LinearMap.mem_ker]
  have hdef : ∀ x ∈ orth (VS D) U, (VS D).hT x x = 0 → x = 0 := fun x hx h => by
    by_contra hne
    have := GlobalTheory.T.totallyPositive_orthogonal_of_two_flagExtendedSpaces D X Y u u' F F' w hw hG x hx hne
    rw [h, map_zero] at this; exact lt_irrefl _ this
  have hUW : U ⊓ orth (VS D) U = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hxU, hxW⟩
    exact (Submodule.mem_bot _).2 (hdef x hxW ((memW x).1 hxW x hxU))
  obtain ⟨hdec, hloc0⟩ := GlobalTheory.T.orthogonal_decomposition_local_nondegenerate D U hUW

  obtain ⟨b, hbs, hbspan, hli⟩ := exists_linearIndependent D.host.E
    ((Λ₀ ⊓ toO (VS D) (orth (VS D) U) : LV D) : Set (VS D).V)
  have hspanW : Submodule.span D.host.E b = orth (VS D) U := by
    rw [hbspan]; apply le_antisymm
    · rw [Submodule.span_le]; exact fun x hx => hx.2
    · intro x hx
      obtain ⟨n, hn, hnx⟩ := exists_nat_smul_mem Λ₀ h0 x
      have hmem : (n : D.host.E) • x ∈ Submodule.span D.host.E
          ((Λ₀ ⊓ toO (VS D) (orth (VS D) U) : LV D) : Set (VS D).V) :=
        Submodule.subset_span ⟨hnx, (orth (VS D) U).smul_mem _ hx⟩
      have hn' : (n : D.host.E) ≠ 0 := by exact_mod_cast hn.ne'
      have := Submodule.smul_mem _ ((n : D.host.E)⁻¹) hmem
      rwa [smul_smul, inv_mul_cancel₀ hn', one_smul] at this
  haveI : Finite b := hli.finite
  haveI : Fintype b := Fintype.ofFinite b
  have hvΛ : ∀ i : b, (i : (VS D).V) ∈ Λ₀ := fun i => (hbs i.2).1
  have hvW : ∀ i : b, (i : (VS D).V) ∈ orth (VS D) U := fun i => (hbs i.2).2
  let B : Matrix b b D.host.E := fun i j => (VS D).hT (j : (VS D).V) (i : (VS D).V)
  have hBdet : B.det ≠ 0 := by
    intro hd
    obtain ⟨α, hα0, hα⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hd
    apply hα0
    have hj : ∀ j : b, (VS D).hT (j : (VS D).V) (∑ i, α i • (i : (VS D).V)) = 0 := by
      intro j
      have := congrFun hα j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, B] at this
      rw [map_sum]
      simpa [map_smul, smul_eq_mul, mul_comm] using this
    have hxW : (∑ i, α i • (i : (VS D).V)) ∈ orth (VS D) U :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hvW i)
    have hxx : ∀ x', (∀ j : b, (VS D).hT (j : (VS D).V) x' = 0) →
        (VS D).hT (∑ i, α i • (i : (VS D).V)) x' = 0 := by
      intro x' hx'
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, hx' i, smul_zero]
    have h0' := hdef _ hxW (hxx _ hj)
    funext i
    exact Fintype.linearIndependent_iff.1 hli α h0' i
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.2 hBdet
  obtain ⟨c, hc0, hc⟩ := exists_nat_mul_fin (D := D) (fun ij : b × b => B⁻¹ ij.1 ij.2)
  refine ⟨c, hc0, fun Λ hΛ hloc y hyW hy => mem_of_loc Z Λ hΛ _ fun p => ?_⟩
  obtain ⟨h, hh, himg⟩ := hloc p
  have hfix : ∀ x ∈ U, h (baseChange₂ D p x) = baseChange₂ D p x := fun x hx =>
    GlobalTheory.FrameSpanLat.fix_span F F' Z FP hB hR p hh hx
  have hun := complement_unitary_preserves_form (FP p) hh
  have hform : ∀ a b, LocFacts₂ Z.M p (baseChange₂ D p a) (baseChange₂ D p b) = (D.s.atP p).ιE ((VS D).hT b a) :=
    fun a b => baseChangeAt_form Z.M p (Z.hcj p) a b
  have horthW : ∀ a ∈ orth (VS D) U, ∀ x ∈ U, LocFacts₂ Z.M p (baseChange₂ D p a) (baseChange₂ D p x) = 0 := fun a ha x hx => by
    rw [hform, (memW a).1 ha x hx, map_zero]
  have hy'o : ∀ x ∈ U, LocFacts₂ Z.M p (h.symm (baseChange₂ D p y)) (baseChange₂ D p x) = 0 := fun x hx => by
    rw [← hun, LinearEquiv.apply_symm_apply, hfix x hx]; exact horthW y hyW x hx
  let Sb := Submodule.span (D.s.atP p).Ep (Set.range fun i : b => baseChange₂ D p (i : (VS D).V))
  let SU := Submodule.span (D.s.atP p).Ep (baseChange₂ D p '' (U : Set (VS D).V))
  have hSbo : ∀ s ∈ Sb, ∀ x ∈ U, LocFacts₂ Z.M p s (baseChange₂ D p x) = 0 := by
    intro s hs x hx
    induction hs using Submodule.span_induction with
    | mem s hs => obtain ⟨i, rfl⟩ := hs; exact horthW _ (hvW i) x hx
    | zero => exact localForm_zero_left Z p _
    | add a a' _ _ ha ha' => rw [localForm_add_left, ha, ha', add_zero]
    | smul e a _ ha => rw [localForm_smul_left, ha, mul_zero]
  have hbcW : ∀ a ∈ orth (VS D) U, baseChange₂ D p a ∈ Sb := by
    intro a ha
    rw [← hspanW] at ha
    have ha' : a ∈ Submodule.span D.host.E (Set.range (fun i : b => (i : (VS D).V))) := by
      rwa [Subtype.range_coe]
    obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun D.host.E).1 ha'
    rw [map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [baseChange_smul₂]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have htop : ∀ z : Vp D p, z ∈ Sb ⊔ SU := by
    intro z
    have : z ∈ Submodule.span (D.s.atP p).Ep (Set.range (baseChange₂ D p)) := by rw [span_baseChange_eq_top]; trivial
    refine (Submodule.span_le.2 ?_) this
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha, b', hb', rfl⟩ := hdec x
    rw [map_add]
    exact Submodule.add_mem_sup (hbcW a ha) (Submodule.subset_span ⟨b', hb', rfl⟩)
  have hy'Sb : h.symm (baseChange₂ D p y) ∈ Sb := by
    obtain ⟨s1, hs1, s2, hs2, hsum⟩ := Submodule.mem_sup.1 (htop (h.symm (baseChange₂ D p y)))
    have hs2o : ∀ x ∈ U, LocFacts₂ Z.M p s2 (baseChange₂ D p x) = 0 := fun x hx => by
      have e2 : s2 = h.symm (baseChange₂ D p y) - s1 := by rw [← hsum]; abel
      rw [e2, localForm_sub_left, hy'o x hx, hSbo s1 hs1 x hx, sub_zero]
    have := hloc0 Z p s2 hs2 hs2o
    rw [← hsum, this, add_zero]; exact hs1
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun (D.s.atP p).Ep).1 hy'Sb

  have hK : ∀ i : b, LocFacts₂ Z.M p (baseChange₂ D p y) (h (baseChange₂ D p (i : (VS D).V))) ∈ (Z.M p).L.O := by
    intro i
    have ht : h (baseChange₂ D p (i : (VS D).V)) ∈ lattice₂ D Z.M p Λ := by
      rw [← himg]; exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, hvΛ i, rfl⟩)
    have hto : ∀ x ∈ U, LocFacts₂ Z.M p (h (baseChange₂ D p (i : (VS D).V))) (baseChange₂ D p x) = 0 := fun x hx => by
      rw [← hfix x hx, hun]; exact horthW _ (hvW i) x hx
    have htK := GlobalTheory.T.completion_lattice_inf_orth_eq_orth_part D Z U hdec (hloc0 Z) Λ hΛ p _ ht hto
    generalize h (baseChange₂ D p (i : (VS D).V)) = t at htK
    induction htK using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨k, hk, rfl⟩ := hs
      rw [hform]; exact iota_mem_O' Z p (hy k hk)
    | zero => rw [localForm_zero_right₂]; exact (Z.M p).L.O.zero_mem
    | add a a' _ _ ha ha' => rw [localForm_add_right₂]; exact (Z.M p).L.O.add_mem ha ha'
    | smul o a _ ha =>
      rw [Subring.smul_def, localForm_smul_right₂]
      exact (Z.M p).L.O.mul_mem (cj_mem Z p o.2) ha
  have hrel : (fun i : b => LocFacts₂ Z.M p (baseChange₂ D p y) (h (baseChange₂ D p (i : (VS D).V)))) =
      Matrix.vecMul β (B.map (D.s.atP p).ιE) := by
    funext i
    have e1 : LocFacts₂ Z.M p (baseChange₂ D p y) (h (baseChange₂ D p (i : (VS D).V))) =
        LocFacts₂ Z.M p (h.symm (baseChange₂ D p y)) (baseChange₂ D p (i : (VS D).V)) := by
      have := hun (h.symm (baseChange₂ D p y)) (baseChange₂ D p (i : (VS D).V))
      rwa [LinearEquiv.apply_symm_apply] at this
    rw [e1, ← hβ, localForm_sum_left]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [localForm_smul_left, hform]
  have hβeq : β = Matrix.vecMul (fun i : b => LocFacts₂ Z.M p (baseChange₂ D p y) (h (baseChange₂ D p (i : (VS D).V))))
      (B⁻¹.map (D.s.atP p).ιE) := by
    rw [hrel, Matrix.vecMul_vecMul, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hBu,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.vecMul_one]
  have hmem : ∀ j : b, (c : (D.s.atP p).Ep) * β j ∈ (Z.M p).L.O := by
    intro j
    have e : (c : (D.s.atP p).Ep) * β j = ∑ k : b, LocFacts₂ Z.M p (baseChange₂ D p y) (h (baseChange₂ D p (k : (VS D).V))) *
        (D.s.atP p).ιE ((c : D.host.E) * B⁻¹ k j) := by
      conv_lhs => rw [hβeq]
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Finset.mul_sum, map_mul, map_natCast]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    exact Subring.sum_mem _ fun k _ => (Z.M p).L.O.mul_mem (hK k) (iota_mem_O' Z p (hc (k, j)))
  have hcy' : (c : (D.s.atP p).Ep) • h.symm (baseChange₂ D p y) ∈ lattice₂ D Z.M p Λ₀ := by
    rw [← hβ, Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [smul_smul]
    have e : ((c : (D.s.atP p).Ep) * β j) • baseChange₂ D p (j : (VS D).V) =
        (⟨_, hmem j⟩ : (Z.M p).L.O) • baseChange₂ D p (j : (VS D).V) := rfl
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hvΛ j, rfl⟩)
  rw [baseChange_smul₂, map_natCast, ← himg, ← LinearEquiv.apply_symm_apply h (baseChange₂ D p y), ← h.map_smul]
  exact Submodule.mem_map_of_mem hcy'
end GlobalTheory.CompScale
