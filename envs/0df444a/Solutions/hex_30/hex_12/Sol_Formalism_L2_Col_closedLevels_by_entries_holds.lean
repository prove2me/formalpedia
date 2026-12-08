-- Prove2me | solution 1 for Formalism.L2.Col.closedLevels_by_entries_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T17:07:42.913883+00:00
-- url     : https://prove2.me/submissions/924d5a67-665d-4b12-a0a4-65a5335b9f61

import Mathlib
import Definitions.hex_d0.hex_25.Def_Formalism_LocalToGlobal_Columns_OcbLevIsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Theorems.hex_18.hex_24.Thm_Formalism_L2_Col_sl_ocbH
import Theorems.hex_6e.hex_bf.Thm_Formalism_L2_Col_sl_ocbM_ins
import Theorems.hex_b1.hex_32.Thm_Formalism_L2_Col_sl_ocbM_ins_row
import Theorems.hex_13.hex_4f.Thm_Formalism_L2_Col_sl_ocbM_ins_late
import Theorems.hex_b7.hex_eb.Thm_Formalism_L2_Col_character_level_zero_entries
import Theorems.hex_23.hex_d9.Thm_Formalism_L2_Col_sl_lamJsym_ent
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_6f.hex_0e.Thm_Formalism_L2_Col_N_eq_blocks
import Theorems.hex_a0.hex_fe.Thm_Formalism_L2_Col_N_pred_eq
import Theorems.hex_c0.hex_d2.Thm_Formalism_L2_Col_colLevSym_mid_H
import Theorems.hex_f8.hex_f8.Thm_Formalism_L2_Col_colLevSym_mid_lam
import Theorems.hex_05.hex_b0.Thm_Formalism_L2_Col_colLevSym_pred
import Theorems.hex_29.hex_f1.Thm_Formalism_L2_Col_r_eq_sym
import Theorems.hex_46.hex_2c.Thm_Formalism_L2_Col_t_pos
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
namespace Formalism.L2.Col
theorem _root_.solution : OcbLevIsSym := by
  intro X Pr R Ch m2 hm
  refine ⟨sl_ocbH Ch m2 hm, fun j hj w hbar => ?_⟩
  have hr := r_eq_sym R
  have hrm : R.r = R.k + R.m - 1 := rfl
  have hN := N_eq_blocks R j
  have hpsi : psi0P Ch w.1 = Ch.psi0 w := by
    unfold psi0P
    rw [dif_pos w.2]
  have hchi : chiP Ch w.1 = extChi (fun s => Ch.chi s w) := by
    unfold chiP
    rw [dif_pos w.2]
    rfl
  rw [hpsi, hchi]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have key : ∀ l : Lev (𝓞 X.E ⧸ w.1.asIdeal) X.K (R.N 0),
        l = ⟨HX _ (R.N 0) R.k R.t 0, lamX (Ch.psi0 w) (extChi fun s => Ch.chi s w) (R.N 0) R.k R.m R.t 0⟩ →
        ∀ M : ↥l.H, ((l.lam M : X.Kˣ) : X.K) = ocbXLam (Ch.psi0 w) (extChi fun s => Ch.chi s w) R.k 0 R.t M.1 := by
      intro l hl M
      subst hl
      exact character_level_zero_entries _ _ (by simp [Ranks.N]) M
    exact key _ (by unfold colLevSym; rw [if_pos rfl]; unfold colLev; rw [if_pos (by omega)]) hbar
  · by_cases htop : j + 1 = R.m
    · have hNp := N_pred_eq htop
      have key : ∀ l : Lev (𝓞 X.E ⧸ w.1.asIdeal) X.K (R.N j),
          l = ⟨HJsym _ (R.N j) R.k R.r R.t j R.rS (r_le_N_of_le htop.ge),
            lamJsym (Ch.psi0 w) (extChi fun s => Ch.chi s w) (R.N j) R.k R.r R.t j R.rS (r_le_N_of_le htop.ge)⟩ →
          ∀ M : ↥l.H, ((l.lam M : X.Kˣ) : X.K) = ocbXLam (Ch.psi0 w) (extChi fun s => Ch.chi s w) R.k j R.t M.1 := by
        intro l hl M
        subst hl
        refine sl_lamJsym_ent _ _ _ hr (c := 0) (by omega) hNp (t_pos R) M M.1 (fun i _ => rfl) (fun i h1 h2 => by omega)
          (fun i _ => by simp) (fun s _ a b => ?_)
        rw [show R.r + s * R.t + a = R.k + j + s * R.t + a by omega, show R.r + s * R.t + b = R.k + j + s * R.t + b by omega]
      exact key _ (by rw [colLevSym_pred Ch htop]; rfl) hbar
    · have h1 : j + 1 < R.m := by omega
      have hM : insGL (𝓞 X.E ⧸ w.1.asIdeal) (R.N j) (R.m - 1 - j) R.k (R.N j + (R.m - 1 - j)) (colK_le_N R j) rfl hbar.1 ∈
          HJsym (𝓞 X.E ⧸ w.1.asIdeal) (R.N j + (R.m - 1 - j)) R.k R.r R.t j R.rS (r_le_Y (by omega)) := by
        have key : ∀ x, x ∈ (colLevSym Ch j w).H → insGL (𝓞 X.E ⧸ w.1.asIdeal) (R.N j) (R.m - 1 - j) R.k (R.N j + (R.m - 1 - j))
            (colK_le_N R j) rfl x ∈ HJsym (𝓞 X.E ⧸ w.1.asIdeal) (R.N j + (R.m - 1 - j)) R.k R.r R.t j R.rS (r_le_Y (by omega)) := by
          intro x hx
          rw [colLevSym_mid_H Ch (by omega) h1 w] at hx
          exact hx
        exact key hbar.1 hbar.2
      rw [colLevSym_mid_lam Ch (by omega) h1 w hbar hM]
      have hk := colK_le_N R j
      refine sl_lamJsym_ent _ _ _ hr (c := R.m - 1 - j) (by omega) (by omega) (t_pos R) ⟨_, hM⟩ hbar.1
        (fun i hi => ?_) (fun i i1 i2 => sl_ocbM_ins_row (c := R.m - 1 - j) hk rfl hbar.1 i (i + 1) i1 i2 (by omega))
        (fun i hi => ?_) (fun s hs a b => ?_)
      · have := sl_ocbM_ins (c := R.m - 1 - j) hk rfl hbar.1 i (i + 1) (by omega) (by omega)
        rwa [if_pos (by omega), if_pos (by omega)] at this
      · show ocbM (insGL _ _ _ _ _ hk rfl hbar.1) i (i + 1) = _
        rw [sl_ocbM_ins_late (c := R.m - 1 - j) hk rfl hbar.1 i (i + 1) hi (by omega), show i + 1 - (R.m - 1 - j) = i - (R.m - 1 - j) + 1 by omega]
      · show ocbM (insGL _ _ _ _ _ hk rfl hbar.1) _ _ = _
        rw [sl_ocbM_ins_late (c := R.m - 1 - j) hk rfl hbar.1 _ _ (by omega) (by omega),
          show R.r + s * R.t + a - (R.m - 1 - j) = R.k + j + s * R.t + a by omega,
          show R.r + s * R.t + b - (R.m - 1 - j) = R.k + j + s * R.t + b by omega]
end Formalism.L2.Col
