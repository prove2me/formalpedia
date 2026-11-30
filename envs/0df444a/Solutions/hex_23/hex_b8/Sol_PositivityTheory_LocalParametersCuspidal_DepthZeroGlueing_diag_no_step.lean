-- Prove2me | solution 1 for PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.diag_no_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:29:09.034347+00:00
-- url     : https://prove2.me/submissions/8837f7ce-9102-498d-988b-d7211ce6d4b1

import Mathlib
import Definitions.hex_bd.hex_2c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroCuspidalLL_1bce63c678141676
import Definitions.hex_1c.hex_6c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsLevelOne
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_62.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_SuperDiagUSingle
import Theorems.hex_cb.hex_d2.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_mem_fixed_iff
import Theorems.hex_74.hex_c3.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_mem_fixed_iff_le
import Theorems.hex_80.hex_72.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_U_val
import Theorems.hex_ae.hex_10.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_U_mul
import Theorems.hex_b8.hex_9c.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_U_mem_KO
import Theorems.hex_36.hex_a9.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_U_mem_KOne
import Theorems.hex_44.hex_62.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_diag_conj_U
import Theorems.hex_20.hex_5c.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_fixed_of_KO
import Theorems.hex_98.hex_f9.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_whit_U
import Theorems.hex_08.hex_fa.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_hltB
import Theorems.hex_59.hex_88.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_U_mem_unipRad
import Theorems.hex_7c.hex_7b.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_unipRad_eq_U
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_89.hex_77.Thm_GlobalTheory_DepthZeroJac_depthZeroJacquetInjective
import Theorems.hex_0a.hex_9f.Thm_GlobalTheory_DepthZeroJac_step
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_0c.hex_dc.Thm_GlobalTheory_OppRad_step
import Theorems.hex_ea.hex_a7.Thm_GlobalTheory_OppRad_un_val
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a9.hex_19.Thm_GlobalTheory_StepData_mem_KO
import Theorems.hex_45.hex_b9.Thm_GlobalTheory_StepData_residue_eq_zero_iff_lt
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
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
import Theorems.hex_7a.hex_89.Thm_P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
import Theorems.hex_ee.hex_6b.Thm_P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
import Theorems.hex_21.hex_6f.Thm_P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.OppRad.un_val
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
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
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Whittaker
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.LocalParametersCuspidal PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
theorem _root_.solution {M : ℕ} (π : IrrRep (GL (Fin (M + 1)) k)) (hπ : IsCuspidal π.ρ) {ψ : AddChar k Circle}
    (hψ : IsLevelOne ψ) {l : Module.Dual ℂ π.V} (hl : IsFunctional ψ π.ρ l) {w : π.V}
    (hw : w ∈ fixed π.ρ (KOne k (Fin (M + 1)))) (τ : Fin (M + 1) → kˣ)
    (hmono : Monotone fun a => valuation k (τ a : k)) (p : Fin M)
    (hp : valuation k (τ p.castSucc : k) < valuation k (τ p.succ : k)) :
    l (π.ρ (GroundTheory.Automorphic.Iwasawa.diagGL k (M + 1) τ) w) = 0 := by
  classical
  haveI : Fintype 𝓀[k] := Fintype.ofFinite _
  have hP := hPB p
  have hlt := hltB p
  let lift : 𝓀[k] → 𝒪[k] := Function.surjInv IsLocalRing.residue_surjective
  have hlift : ∀ x, IsLocalRing.residue 𝒪[k] (lift x) = x := Function.surjInv_eq _
  let Yc : (Fin (M + 1) → Fin (M + 1) → 𝓀[k]) → Matrix (Fin (M + 1)) (Fin (M + 1)) k :=
    fun c => Matrix.of fun a b => ((lift (c a b) : 𝒪[k]) : k)
  have hYc : ∀ c a b, valuation k (Yc c a b) ≤ 1 := fun c a b => (lift (c a b)).2
  let s : π.V := ∑ c, π.ρ (U (PB p) hP (Yc c)) w
  have hinv : ∀ Y : Matrix (Fin (M + 1)) (Fin (M + 1)) k, (∀ a b, valuation k (Y a b) ≤ 1) →
      π.ρ (U (PB p) hP Y) s = s := by
    intro Y hY
    let r : Fin (M + 1) → Fin (M + 1) → 𝓀[k] := fun a b => IsLocalRing.residue 𝒪[k] ⟨Y a b, hY a b⟩
    have step : ∀ c, π.ρ (U (PB p) hP Y) (π.ρ (U (PB p) hP (Yc c)) w) = π.ρ (U (PB p) hP (Yc (c + r))) w := by
      intro c
      let Z : Matrix (Fin (M + 1)) (Fin (M + 1)) k := Y + Yc c - Yc (c + r)
      have hZ : U (PB p) hP Z ∈ KOne k (Fin (M + 1)) := by
        apply U_mem_KOne
        intro a b _
        have e1 : Z a b = ((⟨Y a b, hY a b⟩ + lift (c a b) - lift (c a b + r a b) : 𝒪[k]) : k) := by
          simp [Z, Yc]
        rw [e1, ← GlobalTheory.StepData.residue_eq_zero_iff_lt, map_sub, map_add, hlift, hlift]
        simp only [r]
        ring
      rw [← rho_mul, U_mul, show Y + Yc c = Yc (c + r) + Z by simp [Z], ← U_mul, rho_mul,
        (mem_fixed_iff _ _ _).1 hw _ hZ]
    simp only [s, map_sum, step]
    exact Fintype.sum_equiv (Equiv.addRight r) _ _ (fun c => rfl)
  have hsK : s ∈ fixed π.ρ (KOne k (Fin (M + 1))) :=
    Submodule.sum_mem _ fun c _ => fixed_of_KO π.ρ hw (U_mem_KO (PB p) hP _ fun a b _ => hYc c a b)
  have hs : s ∈ fixed π.ρ (KOne k (Fin (M + 1)) ⊔ (unipRad k (eTwo p) ⊓ KO k (Fin (M + 1)))) := by
    rw [mem_fixed_iff_le] at hsK ⊢
    refine sup_le hsK fun g hg => ?_
    obtain ⟨hg1, hg2⟩ := Subgroup.mem_inf.1 hg
    have hgU : g = U (PB p) hP (g : Matrix (Fin (M + 1)) (Fin (M + 1)) k) := Units.ext (unipRad_eq_U p hg1)
    have hint := (GlobalTheory.StepData.mem_KO.1 hg2).1
    show π.ρ g s = s
    rw [hgU]
    exact hinv _ fun a b => hint a b
  have h0l : (0 : Fin (M + 1)) ≠ Fin.last M := by
    intro h
    have := congrArg Fin.val h
    simp at this
    have := p.isLt
    omega
  have hne : unipRad k (eTwo p) ≠ ⊥ := by
    intro hbot
    have hmem := U_mem_unipRad (k := k) p (Matrix.of fun _ _ => (1 : k))
    rw [hbot, Subgroup.mem_bot] at hmem
    have := congrArg (fun g : GL (Fin (M + 1)) k => (g : Matrix (Fin (M + 1)) (Fin (M + 1)) k) 0 (Fin.last M)) hmem
    simp only [U_val, Units.val_one, Matrix.add_apply, Matrix.one_apply_ne h0l, maskM] at this
    rw [if_pos ⟨by simp, by simp⟩] at this
    simp at this
  have : Subsingleton (Jacquet π.ρ (unipRad k (eTwo p))) := hπ.2 2 (dTwo p) (eTwo p) hne
  have hs0 : s = 0 := GlobalTheory.DepthZeroJac.depthZeroJacquetInjective k (M + 1) 2 (dTwo p) (eTwo p)
    (GlobalTheory.SplitRead.Irr.ofIrrRep π) s hs (Subsingleton.elim _ _)
  have heach : ∀ c, l (π.ρ (GroundTheory.Automorphic.Iwasawa.diagGL k (M + 1) τ) (π.ρ (U (PB p) hP (Yc c)) w)) =
      l (π.ρ (GroundTheory.Automorphic.Iwasawa.diagGL k (M + 1) τ) w) := by
    intro c
    rw [← rho_mul, show GroundTheory.Automorphic.Iwasawa.diagGL k (M + 1) τ * U (PB p) hP (Yc c) =
      (GroundTheory.Automorphic.Iwasawa.diagGL k (M + 1) τ * U (PB p) hP (Yc c) *
        (GroundTheory.Automorphic.Iwasawa.diagGL k (M + 1) τ)⁻¹) * GroundTheory.Automorphic.Iwasawa.diagGL k (M + 1) τ by group,
      rho_mul, diag_conj_U]
    apply whit_U hψ π.ρ hl (PB p) hP hlt
    intro a b hab
    have ha : valuation k (τ a : k) ≤ valuation k (τ p.castSucc : k) :=
      hmono (Fin.le_iff_val_le_val.2 (by simpa using hab.1))
    have hb : valuation k (τ p.succ : k) ≤ valuation k (τ b : k) :=
      hmono (Fin.le_iff_val_le_val.2 (by simpa using hab.2))
    have hb0 : valuation k (τ b : k) ≠ 0 := by simp
    simp only [Matrix.of_apply, map_mul, map_inv₀]
    calc valuation k (τ a : k) * valuation k (Yc c a b) * (valuation k (τ b : k))⁻¹
        ≤ valuation k (τ a : k) * 1 * (valuation k (τ b : k))⁻¹ := by gcongr; exact hYc c a b
      _ < 1 := by
        rw [mul_one, mul_inv_lt_iff₀ (zero_lt_iff.2 hb0), one_mul]
        exact lt_of_le_of_lt ha (lt_of_lt_of_le hp hb)
  have hsum : l (π.ρ (GroundTheory.Automorphic.Iwasawa.diagGL k (M + 1) τ) s) =
      (Fintype.card (Fin (M + 1) → Fin (M + 1) → 𝓀[k]) : ℂ) *
        l (π.ρ (GroundTheory.Automorphic.Iwasawa.diagGL k (M + 1) τ) w) := by
    simp only [s, map_sum, heach, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hs0, map_zero, map_zero] at hsum
  have hc : (Fintype.card (Fin (M + 1) → Fin (M + 1) → 𝓀[k]) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  exact (mul_eq_zero.1 hsum.symm).resolve_left hc
end PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
