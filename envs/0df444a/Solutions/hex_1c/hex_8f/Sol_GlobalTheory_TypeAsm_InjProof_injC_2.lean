-- Prove2me | solution 2 for GlobalTheory.TypeAsm.InjProof.injC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:45.772023+00:00
-- url     : https://prove2.me/submissions/cb767d9b-2321-4fff-833e-6c4192c253c4

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_62.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqCHolds
import Definitions.hex_c2.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivFramesSameSecondLatticeFiberProofStatement
import Definitions.hex_90.hex_6d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfPositions
import Definitions.hex_de.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermDeterminedByFrameClassAndIsometry
import Theorems.hex_b9.hex_84.Thm_GlobalTheory_TypeAsm_InjProof_fix_X
import Theorems.hex_4a.hex_ba.Thm_GlobalTheory_TypeAsm_InjProof_B_sw
import Theorems.hex_81.hex_30.Thm_GlobalTheory_TypeAsm_InjProof_core
import Theorems.hex_0b.hex_24.Thm_GlobalTheory_TypeAsm_InjProof_fixedFrameOfWord_isotropicSpan_eq
import Theorems.hex_86.hex_ca.Thm_P2M_GlobalTheory_TypeAsm_InjProof_Ft_e__d033dea14050
import Theorems.hex_5f.hex_84.Thm_GlobalTheory_TypeAsm_InjProof_orth_of
import Theorems.hex_f7.hex_87.Thm_GlobalTheory_TypeAsm_InjProof_of_orth
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_4c.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_core
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_03.hex_00.Thm_GlobalTheory_DegAsm_AdaptInv_sitesCommonSpace_v0_eq_Vp
import Theorems.hex_43.hex_05.Thm_GlobalTheory_DegAsm_AdaptInv_x_eq
import Theorems.hex_f4.hex_7e.Thm_GlobalTheory_DegCnt_NFGeom_full
import Theorems.hex_07.hex_c1.Thm_GlobalTheory_T_equivFramesSameSecondLatticeFiber_proof
import Theorems.hex_40.hex_5e.Thm_GlobalTheory_TypeAsm_eqC_holds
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
import Theorems.hex_e8.hex_fe.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_NLam_symm_6da755d1960d
import Theorems.hex_82.hex_e0.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_NLam_trans_64930ef628e1
import Theorems.hex_3d.hex_b4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_N_X_2a62ab3d94ee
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
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.InjProof
open Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TypeAsm.InjProof
theorem _root_.solution : InjC := by
  intro D large₂ X Y u hStd W HW hEmb t₁ t₂ hN hlam hEqv h hH₁ hH₂
  obtain ⟨N, hd, hS, hS'⟩ := hN
  obtain ⟨hEq', n, a, hnL, ha_isom, ha_gmap, ha_fix, n', hn'L, hlin⟩ := GlobalTheory.T.equivFramesSameSecondLatticeFiber_proof D large₂ X Y u hStd t₁ t₂ hlam hEqv
  have hXF := fixedFrameOfWord_isotropicSpan_eq (X := X) u

  have hI : ∀ x ∈ (F0 X u).X, (∀ v ∈ V0 (F0 X u) (Ft t₁), (HV D).B v x = 0) → x ∈ (Ft t₁).X := by
    intro x hx hperp
    have hfull := (GlobalTheory.DegCnt.NFGeom.full N).2.2.2.2.2.1
    rw [GlobalTheory.DegAsm.AdaptInv.x_eq hS] at hfull
    rw [GlobalTheory.DegAsm.AdaptInv.sitesCommonSpace_v0_eq_Vp hS hS'] at hfull
    have := ((hfull x hx).1 hperp).2
    rwa [GlobalTheory.DegAsm.AdaptInv.x_eq hS'] at this
  have hnX : ∀ x ∈ (F0 X u).X, n x ∈ (F0 X u).X := by
    rw [hXF]; exact Formalism.MainNotions.BridgeLemma₂.c3eqv_N_X hnL
  have hnsX : ∀ x ∈ (F0 X u).X, n.symm x ∈ (F0 X u).X := by
    rw [hXF]; exact Formalism.MainNotions.BridgeLemma₂.c3eqv_N_X (Formalism.MainNotions.BridgeLemma₂.c3eqv_NLam_symm hnL)
  have hn'X : ∀ x ∈ (F0 X u).X, n' x ∈ (F0 X u).X := by
    rw [hXF]; exact Formalism.MainNotions.BridgeLemma₂.c3eqv_N_X hn'L
  have hn'sX : ∀ x ∈ (F0 X u).X, n'.symm x ∈ (F0 X u).X := by
    rw [hXF]; exact Formalism.MainNotions.BridgeLemma₂.c3eqv_N_X (Formalism.MainNotions.BridgeLemma₂.c3eqv_NLam_symm hn'L)
  have hnP : ∀ x, (∀ b : Fin D.R.rS, (HV D).B ((F0 X u).e b.castSucc) x = 0) → n x - x ∈ (F0 X u).X := by
    intro x hx; rw [hXF]; exact hnL.2.2 x (orth_of u hx)
  have hnsP : ∀ x, (∀ b : Fin D.R.rS, (HV D).B ((F0 X u).e b.castSucc) x = 0) → n.symm x - x ∈ (F0 X u).X := by
    intro x hx; rw [hXF]; exact (Formalism.MainNotions.BridgeLemma₂.c3eqv_NLam_symm hnL).2.2 x (orth_of u hx)
  have hn'P : ∀ x, (∀ b : Fin D.R.rS, (HV D).B ((F0 X u).e b.castSucc) x = 0) → n' x - x ∈ (F0 X u).X := by
    intro x hx; rw [hXF]; exact hn'L.2.2 x (orth_of u hx)
  have hn : ∀ x y, (HV D).B (n x) (n y) = (HV D).B x y := fun x y => hnL.1.1 y x
  have hG₂ : ∀ c, (Ft t₂).e c = n (t₁.lin (a (n' ((F0 X u).e c)))) := by
    intro c; rw [Ft_e', hlin]; rfl
  have hemb : ∀ w : W, ∀ c, (HV D).B ((F0 X u).e c) (W.subtype w) = 0 :=
    fun w => (hEmb.2 _).2 (Submodule.mem_sup_left ⟨w, rfl⟩)
  have hkey : ∀ w : W, a (w : (VS D).V) - w ∈ (F0 X u).X := by
    intro w
    obtain ⟨y₁, hy₁, hy₁p, hy₁v⟩ := hH₁ w
    obtain ⟨y₂, hy₂, hy₂p, hy₂v⟩ := hH₂ w
    have hy₂v' : y₂ - n (t₁.lin (a (n' (W.subtype w)))) ∈ (Ft t₂).X := by
      rw [hlin] at hy₂v; exact hy₂v
    exact core (F0 X u) (Ft t₁) (Ft t₂) t₁.lin n n' a (Ft_e' t₁) hG₂ hn hnX hnP hnsX hnsP hn'X hn'P hn'sX
      ha_fix hI (hemb w) (hemb (h w)) hy₁ hy₁p hy₁v hy₂ hy₂p hy₂v'

  have hafX : ∀ x ∈ (F0 X u).X, a x = x := fun x hx => fix_X (a : (VS D).V →ₗ[D.host.E] (VS D).V) ha_fix hx
  have haL : a ∈ NLam t₁.lam' (lf D (X.Fu u)) := by
    refine ⟨⟨ha_isom, ha_gmap⟩, fun j x hx => ?_, fun x hx => ?_⟩
    · have hxX : x ∈ (F0 X u).X := by
        rw [hXF]
        refine (Submodule.span_mono ?_) hx
        rintro _ ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
      rw [hafX x hxX, sub_self]; exact Submodule.zero_mem _
    · have hxP := of_orth u hx
      set F := F0 X u
      have hzz : (HV D).B F.z F.z ≠ 0 := by rw [FlagD.z, F.zz]; exact neg_ne_zero.2 F.hT
      set c := (HV D).B x F.z / (HV D).B F.z F.z
      set x' := x - c • F.z
      have hx'c : ∀ k, (HV D).B (F.e k) x' = 0 := by
        intro k
        refine B_sw ?_
        refine Fin.lastCases ?_ (fun b => ?_) k
        · change (HV D).B x' F.z = 0
          simp only [x', c, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          field_simp
          ring
        · simp only [x', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          have hz0 : (HV D).B F.z (F.e b.castSucc) = 0 := B_sw (F.zperp b)
          rw [B_sw (hxP b), hz0]
          simp
      obtain ⟨y, hy, x0, hx0, hyx⟩ := Submodule.mem_sup.1 ((hEmb.2 x').1 hx'c)
      obtain ⟨w, rfl⟩ := hy
      have hz : a F.z = F.z := ha_fix (Fin.last _)
      have ex : x = W.subtype w + x0 + c • F.z := by rw [hyx]; simp [x']
      have : a x - x = a (W.subtype w) - W.subtype w := by
        rw [ex, map_add, map_add, map_smul, hz, hafX x0 hx0]; abel
      rw [this, ← hXF]
      exact hkey w
  refine GlobalTheory.TypeAsm.eqC_holds D X Y u t₁ t₂ hlam hEq' ⟨n, hnL, n'.trans a,
    Formalism.MainNotions.BridgeLemma₂.c3eqv_NLam_trans hn'L haL, ?_⟩
  rw [hlin]
  ext x; rfl
end GlobalTheory.TypeAsm.InjProof
