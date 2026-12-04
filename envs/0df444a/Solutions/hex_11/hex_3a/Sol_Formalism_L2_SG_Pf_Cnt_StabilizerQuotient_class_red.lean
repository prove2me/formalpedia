-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.StabilizerQuotient.class_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:21:39.010488+00:00
-- url     : https://prove2.me/submissions/a70e9e5b-8cae-4d5d-aa79-65a7705ff236

import Mathlib
import Definitions.hex_04.hex_a9.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_FiniteRepSetOfOrtho
import Definitions.hex_05.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_PerpendicularDefinitionHolds
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_ca.hex_5e.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_UnimodularOfMemGenusOrtho
import Definitions.hex_b5.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_InvMemLocROfUnimod
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
import Definitions.hex_5b.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_TransMemUnipotentIntegral
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_4d.hex_a5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeRowsLift
import Definitions.hex_6d.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_37.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocalUnimodularHolds
import Definitions.hex_9f.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsometryFixFlagAnisotropicVectorOfFixFrame
import Theorems.hex_ab.hex_c2.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_G0_symm_fix_X
import Theorems.hex_32.hex_47.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_retr_apply
import Theorems.hex_92.hex_49.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_retr_conj
import Theorems.hex_60.hex_b5.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_iso_X
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change
import Theorems.hex_d4.hex_08.Thm_Formalism_HermitianLattices_Ext_L3_Cell_InI_zero
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_92.hex_aa.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_add
import Theorems.hex_e5.hex_0d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_smul
import Theorems.hex_ee.hex_4d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_zero
import Theorems.hex_79.hex_4a.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_zero
import Theorems.hex_8c.hex_3d.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_add
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_14.hex_47.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_add
import Theorems.hex_ef.hex_d5.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_add
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_46.hex_b0.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_smul
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_5e.hex_77.Thm_Formalism_L2_SG_Pf_bmap_isom
import Theorems.hex_06.hex_b6.Thm_Formalism_L2_SG_Pf_bmap_sub_mem
import Theorems.hex_22.hex_48.Thm_Formalism_L2_SG_Pf_gmap_apply_mem
import Theorems.hex_b4.hex_69.Thm_Formalism_L2_SG_Pf_gmap_mul_sat
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_ff.hex_a7.Thm_Formalism_MainNotions_BridgeRowsLift_rlift_main
import Theorems.hex_bc.hex_11.Thm_Formalism_MainNotions_BridgeRowsLift_rlift_spl_of_retr
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_0e.hex_77.Thm_P2M_Formalism_L2_SG_Pf_Xa_r__bfda22a3310e
import Theorems.hex_03.hex_ec.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_dual_gmap_26cec8bbfb30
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
import Theorems.hex_df.hex_2e.Thm_split_row_iso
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
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero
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
open scoped Pointwise
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Saturated
open Classical
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Saturated
open Classical
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Saturated
open Classical
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Saturated
open Classical
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Saturated
open Classical
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Saturated
open Classical
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
theorem _root_.solution (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (Tn u)) {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V}
    (hΛ : IsRowLat D F0 Λ) (hΛ' : IsRowLat D F0 Λ') {γ : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hγ : γ ∈ stabF D F0) (hγΛ : Formalism.HermitianLatticesTheory.gmap γ Λ = Λ') :
    ∃ g : G0 F0, Formalism.HermitianLatticesTheory.gmap (g : (VS D).V ≃ₗ[D.host.E] (VS D).V) Λ = Λ' := by
  obtain ⟨f, L, hff, hef, hLp, hzL, hΛeq⟩ := _root_.split_row_iso D u F0 Λ hΛ
  have hee : ∀ a b, (VS D).hT (F0.e a) (F0.e b) = 0 := F0.e_iso
  obtain ⟨hγi, hγX, hγz⟩ := hγ
  have hXX : (F0.X).map (γ : (VS D).V →ₗ[D.host.E] (VS D).V) = F0.X := by
    rw [← Formalism.L2.SG.Pf.Xa_r' F0]
    exact hγX _
  have hX : ∀ x ∈ Submodule.span D.host.E (Set.range F0.e),
      γ x ∈ Submodule.span D.host.E (Set.range F0.e) := fun x hx => by
    change γ x ∈ F0.X
    rw [← hXX]
    exact Submodule.mem_map_of_mem hx
  have hX' : ∀ x ∈ Submodule.span D.host.E (Set.range F0.e),
      γ.symm x ∈ Submodule.span D.host.E (Set.range F0.e) := fun x hx => by
    change x ∈ F0.X at hx
    rw [← hXX, Submodule.mem_map_equiv] at hx
    exact hx
  obtain ⟨β, hβ⟩ : ∃ β : (VS D).V ≃ₗ[D.host.E] (VS D).V, ∀ v, β v = Formalism.L2.SG.Pf.bmap F0.e f γ v :=
    ⟨Formalism.L2.SG.Pf.bEquiv hee hff hef γ hγi hX hX', fun v => rfl⟩
  have hzp : Formalism.L2.SG.Pf.pj F0.e f F0.z = F0.z := Formalism.L2.SG.Pf.pj_perp _ (hLp _ hzL)
  have hβe : ∀ i, β (F0.e i) = F0.e i := fun i => by
    rw [hβ, Formalism.L2.SG.Pf.bmap_apply, Formalism.L2.SG.Pf.pj_e hee hef, sub_zero, map_zero, map_zero, add_zero]
  have hβz : β F0.z = F0.z := by
    rw [hβ, Formalism.L2.SG.Pf.bmap_apply, hzp, sub_self, zero_add, hγz, hzp]
  have hβi : β ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := fun v v' => by
    rw [hβ, hβ]
    exact Formalism.L2.SG.Pf.bmap_isom hee hff hef γ hγi hX' v v'
  let bG : G0 F0 := ⟨β, hβi, fun a => by
    induction a using Fin.lastCases with
    | last => simpa [FlagG.fvec] using hβz
    | cast i => simpa [FlagG.fvec] using hβe i⟩

  set P0 := retr F0.e f with hP0
  have hP0e : ∀ b, P0 (F0.e b) = F0.e b := by
    intro b
    rw [retr_apply]
    simp [Formalism.L2.SG.Pf.hfe' hef]
  have hid : ∀ x ∈ F0.X, P0 x = x := by
    intro x hx
    rw [FlagG.X] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      exact hP0e a
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, hy, hz]
    | smul c y _ hy => rw [map_smul, hy]
  have hran : ∀ y, P0 y ∈ F0.X := fun y => by
    rw [retr_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hP0z : P0 F0.z = 0 := by
    rw [retr_apply]
    simp [(hLp _ hzL _).2]
  have hint : Formalism.MainNotions.BridgeLemma.LInt Λ P0 := by
    have key : latSpan (aaS D) F0.e ⊔ L ⊔ latSpan (fun a => (aaS D a)⁻¹) f ≤
        Λ.comap (P0.restrictScalars (𝓞 D.host.E)) := by
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [latSpan, Submodule.span_le]
        rintro _ ⟨a, x, hx, rfl⟩
        show P0 (x • F0.e a) ∈ Λ
        rw [map_smul, hP0e, hΛeq]
        exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨a, x, hx, rfl⟩))
      · intro l hl
        show P0 l ∈ Λ
        rw [retr_apply]
        simp [(hLp l hl _).2]
      · rw [latSpan, Submodule.span_le]
        rintro _ ⟨a, x, -, rfl⟩
        show P0 (x • f a) ∈ Λ
        rw [map_smul, retr_apply]
        simp [hff]
    rw [← hΛeq] at key
    exact fun l hl => key hl
  have hXβ : ∀ x ∈ F0.X, β x ∈ F0.X := fun x hx => by rw [show β x = x from G0.fix_X bG hx]; exact hx
  have hXβ' : ∀ x ∈ F0.X, β.symm x ∈ F0.X := fun x hx => by
    rw [show β.symm x = x from G0.symm_fix_X bG hx]; exact hx
  have R1 := retr_conj β hXβ hXβ' hβz P0 hid hran hint hP0z
  have R2 := retr_conj γ hX hX' hγz P0 hid hran hint hP0z
  rw [hγΛ] at R2
  have hcm := D.sp.cm.cmUnram
  have hu1 : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT (Formalism.HermitianLatticesTheory.gmap β Λ) := by
    unfold Formalism.HermitianLatticesTheory.IsUnimodular
    rw [Formalism.MainNotions.BridgeLemma₂.c3sub_dual_gmap _ _ hβi, hΛ.2.1.2.1]
  have hu2 : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ' := hΛ'.2.1.2.1
  have hiso := iso_X F0
  obtain ⟨Q1, Q1', hs1, hk1⟩ := Formalism.MainNotions.BridgeRowsLift.rlift_spl_of_retr hcm _ F0.X hu1 hiso _ R1.1 R1.2.1 R1.2.2.1
  obtain ⟨Q2, Q2', hs2, hk2⟩ := Formalism.MainNotions.BridgeRowsLift.rlift_spl_of_retr hcm _ F0.X hu2 hiso _ R2.1 R2.2.1 R2.2.2.1
  have hzX : ∀ x ∈ F0.X, (VS D).hT x F0.z = 0 :=
    Formalism.L2.SG.Pf.hT_span_left (s := Set.range F0.e) (fun x hx => by obtain ⟨a, rfl⟩ := hx; exact F0.z_orth a)
  have hz1 : Q1 F0.z = 0 := hk1 F0.z hzX R1.2.2.2
  have hz2 : Q2 F0.z = 0 := hk2 F0.z hzX R2.2.2.2
  have hXL : ∀ {M : Submodule (𝓞 D.host.E) (VS D).V} {x : (VS D).V}, x ∈ F0.X →
      (x ∈ M ↔ x ∈ XLam M (lf D F0)) := fun {M x} hx => ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
  have hA : ∀ x ∈ F0.X, x ∈ Formalism.HermitianLatticesTheory.gmap β Λ ↔ x ∈ Λ' := by
    intro x hx
    have e1 : x ∈ Formalism.HermitianLatticesTheory.gmap β Λ ↔ x ∈ Λ := by
      conv_lhs => rw [← show β x = x from G0.fix_X bG hx]
      exact Formalism.L2.SG.Pf.gmap_apply_mem β Λ x
    rw [e1, hXL hx, hXL (M := Λ') hx, hΛ.2.2, hΛ'.2.2]
  have hL : ∀ l ∈ Formalism.HermitianLatticesTheory.gmap β Λ, (∀ x ∈ F0.X, (VS D).hT x l = 0) → ∃ l₂ ∈ Λ', l - l₂ ∈ F0.X := by
    intro l hl hlX
    have hm : β.symm l ∈ Λ := by
      rw [← Formalism.L2.SG.Pf.gmap_apply_mem β Λ, LinearEquiv.apply_symm_apply]
      exact hl
    have hmX : ∀ a, (VS D).hT (F0.e a) (β.symm l) = 0 := by
      intro a
      rw [← hβi (F0.e a) (β.symm l), hβe, LinearEquiv.apply_symm_apply]
      exact hlX _ (Submodule.subset_span ⟨a, rfl⟩)
    refine ⟨γ (β.symm l), ?_, ?_⟩
    · rw [← hγΛ]
      exact (Formalism.L2.SG.Pf.gmap_apply_mem γ Λ _).2 hm
    · have h1 := Formalism.L2.SG.Pf.bmap_sub_mem hee γ hγi hX hX' hef (β.symm l) hmX
      rw [← hβ, LinearEquiv.apply_symm_apply] at h1
      have h2 := neg_mem h1
      rw [neg_sub] at h2
      exact h2
  obtain ⟨n, hni, hnX, hnz, -, hnΛ⟩ :=
    Formalism.MainNotions.BridgeRowsLift.rlift_main hiso hu1 hu2 hs1 hs2 hzX hz1 hz2 hA hL
  refine ⟨⟨n * β, (Formalism.HermitianLatticesTheory.isom _).mul_mem hni hβi, fun a => ?_⟩, ?_⟩
  · show n (β (F0.fvec a)) = F0.fvec a
    rw [G0.fix bG a]
    induction a using Fin.lastCases with
    | last => simpa [FlagG.fvec] using hnz
    | cast i =>
      simp only [FlagG.fvec, Fin.snoc_castSucc]
      exact hnX _ (Submodule.subset_span ⟨i, rfl⟩)
  · show Formalism.HermitianLatticesTheory.gmap (n * β) Λ = Λ'
    rw [gmap_mul_sat, hnΛ]
end Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
