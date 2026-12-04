-- Prove2me | solution 1 for Formalism.L2.Ker.xiCpl2_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:12:08.300588+00:00
-- url     : https://prove2.me/submissions/9cac8e40-3961-4f74-ac26-4bb03f7c4b69

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_d0.hex_de.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivFr
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen
import Definitions.hex_42.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivStmt
import Definitions.hex_af.hex_58.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_MemGoodPrimesOfNoExceptional
import Theorems.hex_18.hex_7e.Thm_Formalism_L2_Ker_intAt_natCast_kernel_local_factors
import Theorems.hex_3e.hex_db.Thm_Formalism_L2_Ker_ybSet_props2
import Theorems.hex_eb.hex_6b.Thm_Formalism_L2_Ker_representative_mem
import Theorems.hex_0a.hex_ef.Thm_Formalism_L2_Ker_mem_asIdeal_of_mem_divs
import Theorems.hex_5d.hex_f4.Thm_Formalism_L2_Ker_tilde_lattice_restrict_mem
import Theorems.hex_df.hex_19.Thm_Formalism_L2_Ker_fourierTwist_add_integral
import Theorems.hex_b5.hex_c0.Thm_P2M_Formalism_L2_Ker_frame_mem_lattice_iff_std__7062a068c74d
import Theorems.hex_50.hex_f8.Thm_Formalism_L2_Ker_intAt_inv_qOf_pow_mul_cBof
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_af.hex_55.Thm_Formalism_L2_Col_Deco_Ok_hasLift
import Theorems.hex_af.hex_1d.Thm_Formalism_L2_Col_Deco_liftFr_spec
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_37.hex_3c.Thm_Formalism_L2_Col_ciMem_stdAt
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem
import Theorems.hex_bb.hex_15.Thm_Formalism_L2_Col_piT_notMem_vGs
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_3a.hex_97.Thm_Formalism_L2_Ker_IntOff_mul
import Theorems.hex_54.hex_d0.Thm_Formalism_L2_Ker_SNum_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) {u : Pr.Word}
open Classical
namespace Formalism.L2.Ker
theorem _root_.solution (hQ : QE sel (mu : Chr X.F X.E X.K) = ∅) (hPr : Pr.Ok) (hcst : cst.Ok) {m2 : ℕ} (hTI : TopInv Ch sel mu cst m2)
    (p : ChPt (R := R) sel mu u (m2 + 1)) (Y : Set (Sp X.E (R.N (m2 + 1)))) (d : RowPt Pr R sel mu)
    (x z : HomE X.E (R.N (m2 + 1)) (R.N R.m)) (hYm : Y ∈ ybSet sel mu cst p.deco.1.N)
    (hz : z ∈ mulLat (cBof sel mu cst u) (homAt (Sall sel mu u) p.deco.1.N (tilQ sel mu u d).1.N)) :
    XiCpl2 Ch sel mu cst m2 p Y d (x + z) = XiCpl2 Ch sel mu cst m2 p Y d x := by
  classical
  obtain ⟨z', hz', hzeq⟩ := Submodule.mem_map.1 hz
  have hzE : z = ((cBof sel mu cst u : ℕ) : X.E) • z' := by
    rw [← hzeq]
    simp only [LinearMap.smul_apply, LinearMap.id_apply]
    rw [Nat.cast_smul_eq_nsmul (𝓞 X.E), Nat.cast_smul_eq_nsmul X.E]
  subst hzE
  have hz'' : ∀ P ∈ Sall sel mu u, ∀ y ∈ localization₂ P.asIdeal p.deco.1.N, z' y ∈ localization₂ P.asIdeal (tilQ sel mu u d).1.N := hz'
  have hsm : ∀ {k : ℕ} (v : Sp X.E k), ((cBof sel mu cst u : ℕ) : X.E) • v = ((cBof sel mu cst u : ℕ) : 𝓞 X.E) • v := by
    intro k v
    rw [Nat.cast_smul_eq_nsmul (𝓞 X.E), Nat.cast_smul_eq_nsmul X.E]
  have hvG : ∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs := mem_vGs_of_QE_empty sel mu hQ
  have hSr : ∀ P : rowSG Pr sel mu, P.1 ∈ Sall sel mu u := fun P => by
    have h := P.2
    simp only [rowSG, uSG, Finset.mem_union] at h
    simp only [Sall, Finset.mem_union]
    exact Or.inr h
  have hST : ∀ P : Pr.vT u, P.1 ∈ Sall sel mu u := fun P => by
    simp only [Sall, Finset.mem_union]; exact Or.inl P.2
  have hpiG : ∀ w : rowSG Pr sel mu, Pr.piT u ∉ w.1.asIdeal := fun w => piT_notMem_vGs hPr u ⟨w.1, hvG w⟩
  have htil : ∀ (P : rowSG Pr sel mu) (v : Sp X.E (R.N R.m)), v ∈ (tilQ sel mu u d).1.at P.1 →
      prXp X.E R v ∈ d.1.at P.1 ∧ IntAt P.1 (atNL X.E (R.N R.m) (R.N R.m - 1) v) :=
    fun P v hv => tilde_lattice_restrict_mem (N_m_succ R) (Pr.piT u) d (conj_piT_notMem hPr u) hpiG
      (fun i : Fin (R.N R.m - 1) => (⟨i.1, by have := i.2; omega⟩ : Fin (R.N R.m))) (fun i => rfl) P.1 v hv
  have hcBT : ∀ P : Pr.vT u, ((cBof sel mu cst u : ℕ) : 𝓞 X.E) ∈ P.1.asIdeal := by
    intro P
    have hpi : Pr.piT u ∈ P.1.asIdeal := mem_asIdeal_of_mem_divs P.2
    have hTu : ((Pr.T u : ℕ) : 𝓞 X.E) ∈ P.1.asIdeal := by
      rw [← hPr.piT_norm u]
      exact Ideal.mul_mem_right _ _ hpi
    rw [cBof, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hTu
  have hqdvd : ∀ P : rowSG Pr sel mu, Col.qOf P.1 ∣ cBof sel mu cst u := by
    intro P
    unfold cBof
    exact Dvd.dvd.mul_left (dvd_pow (Finset.dvd_prod_of_mem _ (Finset.mem_univ P)) (by have := hcst.B_pos; omega)) _
  have hsg : ∀ (P : rowSG Pr sel mu) {k : ℕ} (i : Fin k), (Pi.single i 1 : Sp X.E k) ∈ stdAt X.E k P.1 := by
    intro P k i
    rw [ciMem_stdAt]
    intro j
    rw [Pi.single_apply]
    split_ifs
    · simpa using intAt_natCast_kernel_local_factors P.1 1
    · simpa using intAt_natCast_kernel_local_factors P.1 0
  have hF : ∀ (P : rowSG Pr sel mu) (v : Sp X.E (R.N (m2 + 1))), v ∈ stdAt X.E (R.N (m2 + 1)) P.1 →
      frsF sel mu p P v ∈ p.deco.1.at P.1 :=
    fun P v hv => (frame_mem_lattice_iff_std' sel mu p P (hvG P) v).2 hv
  have hFs : ∀ (P : rowSG Pr sel mu) (v : Sp X.E (R.N (m2 + 1))), v ∈ p.deco.1.at P.1 →
      (frsF sel mu p P).symm v ∈ stdAt X.E (R.N (m2 + 1)) P.1 := by
    intro P v hv
    apply (frame_mem_lattice_iff_std' sel mu p P (hvG P) _).1
    rw [LinearEquiv.apply_symm_apply]
    exact hv
  have hLs : ∀ (P : rowSG Pr sel mu) (v : Sp X.E (R.N R.m - 1)), v ∈ d.1.at P.1 →
      (d.1.liftFr P).symm v ∈ stdAt X.E (R.N R.m - 1) P.1 := by
    intro P v hv
    apply ((Deco.liftFr_spec (d.2.hasLift P)).1 _).1
    rw [LinearEquiv.apply_symm_apply]
    exact hv
  have hA : phiT X.K p.deco.1 (tilQ sel mu u d).1 (x + ((cBof sel mu cst u : ℕ) : X.E) • z') =
      phiT X.K p.deco.1 (tilQ sel mu u d).1 x := by
    have hiff : ∀ (P : Pr.vT u) (y : Sp X.E (R.N (m2 + 1))), y ∈ p.deco.1.at P.1 →
        (((x + ((cBof sel mu cst u : ℕ) : X.E) • z') y ∈ (tilQ sel mu u d).1.at P.1 ∧
          (tilQ sel mu u d).1.f P ((x + ((cBof sel mu cst u : ℕ) : X.E) • z') y) = p.deco.1.f P y) ↔
        (x y ∈ (tilQ sel mu u d).1.at P.1 ∧ (tilQ sel mu u d).1.f P (x y) = p.deco.1.f P y)) := by
      intro P y hy
      have hzy : z' y ∈ (tilQ sel mu u d).1.at P.1 := hz'' P.1 (hST P) y hy
      have hzy2 : (((cBof sel mu cst u : ℕ) : X.E) • z') y ∈ (tilQ sel mu u d).1.at P.1 := by
        rw [LinearMap.smul_apply, hsm]
        exact Submodule.smul_mem _ _ hzy
      have hf0 : (tilQ sel mu u d).1.f P ((((cBof sel mu cst u : ℕ) : X.E) • z') y) = 0 := by
        rw [LinearMap.smul_apply, hsm, (tilQ sel mu u d).2.f_smul P _ _ hzy,
          Ideal.Quotient.eq_zero_iff_mem.2 (hcBT P), zero_mul]
      rw [LinearMap.add_apply]
      constructor
      · rintro ⟨h1, h2⟩
        have hx : x y ∈ (tilQ sel mu u d).1.at P.1 := by
          have h3 := sub_mem h1 hzy2
          rwa [add_sub_cancel_right] at h3
        refine ⟨hx, ?_⟩
        rw [← h2, (tilQ sel mu u d).2.f_add P _ hx _ hzy2, hf0, add_zero]
      · rintro ⟨h1, h2⟩
        refine ⟨add_mem h1 hzy2, ?_⟩
        rw [(tilQ sel mu u d).2.f_add P _ h1 _ hzy2, hf0, add_zero, h2]
    unfold phiT
    by_cases hc : ∀ P : Pr.vT u, ∀ y ∈ p.deco.1.at P.1,
        x y ∈ (tilQ sel mu u d).1.at P.1 ∧ (tilQ sel mu u d).1.f P (x y) = p.deco.1.f P y
    · rw [if_pos hc, if_pos (fun P y hy => (hiff P y hy).2 (hc P y hy))]
    · rw [if_neg hc, if_neg (fun h => hc (fun P y hy => (hiff P y hy).1 (h P y hy)))]
  have hPhi : ∀ P : rowSG Pr sel mu,
      PhiTop Ch mu cst.sharp m2 P.1 ((d.1.liftFr P).symm.toLinearMap ∘ₗ prXp X.E R ∘ₗ (x + ((cBof sel mu cst u : ℕ) : X.E) • z') ∘ₗ
          (frsF sel mu p P).toLinearMap ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1)))) =
      PhiTop Ch mu cst.sharp m2 P.1 ((d.1.liftFr P).symm.toLinearMap ∘ₗ prXp X.E R ∘ₗ x ∘ₗ
          (frsF sel mu p P).toLinearMap ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1)))) := by
    intro P
    rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add]
    refine hTI P (hvG P) _ _ ?_
    intro s l
    have hs : LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1))) (Pi.single s 1) ∈ stdAt X.E (R.N (m2 + 1)) P.1 := by
      rw [ciMem_stdAt]
      intro j
      exact (ciMem_stdAt P.1 _).1 (hsg P s) _
    have hV := hLs P _ (htil P _ (hz'' P.1 (hSr P) _ (hF P _ hs))).1
    rw [ciMem_stdAt] at hV
    have hq := intAt_inv_qOf_pow_mul_cBof sel mu cst (u := u) P
    have e : (((d.1.liftFr P).symm.toLinearMap ∘ₗ prXp X.E R ∘ₗ (((cBof sel mu cst u : ℕ) : X.E) • z') ∘ₗ
          (frsF sel mu p P).toLinearMap ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1)))) (Pi.single s 1)) l =
        ((cBof sel mu cst u : ℕ) : X.E) * (d.1.liftFr P).symm (prXp X.E R (z' (frsF sel mu p P
          (LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1))) (Pi.single s 1))))) l := by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [e, ← mul_assoc]
    exact IntAt.mul hq (hV l)
  have hft : ∀ P : rowSG Pr sel mu,
      ftY sel mu cst P ((((Pr.piT u : 𝓞 X.E) : X.E)⁻¹ • atNL X.E (R.N R.m) (R.N R.m - 1)) ∘ₗ
          (x + ((cBof sel mu cst u : ℕ) : X.E) • z') ∘ₗ (frsF sel mu p P).toLinearMap) ((frsF sel mu p P).symm (repY Y)) =
      ftY sel mu cst P ((((Pr.piT u : 𝓞 X.E) : X.E)⁻¹ • atNL X.E (R.N R.m) (R.N R.m - 1)) ∘ₗ
          x ∘ₗ (frsF sel mu p P).toLinearMap) ((frsF sel mu p P).symm (repY Y)) := by
    intro P
    have hYP := ybSet_props2 sel mu cst hYm P (hvG P)
    have hr := representative_mem hYP.1
    have hqr : ((Col.qOf P.1 : ℕ) : X.E) • repY Y ∈ p.deco.1.at P.1 := hYP.2.2 _ hr
    have hpiI : IntAt P.1 (((Pr.piT u : 𝓞 X.E) : X.E)⁻¹) := by
      have h0 : ((Pr.piT u : 𝓞 X.E) : X.E) ≠ 0 := by
        intro h
        apply hpiG P
        have h1 : Pr.piT u = 0 := (IsFractionRing.injective (𝓞 X.E) X.E) (by rw [map_zero]; exact h)
        rw [h1]
        exact zero_mem _
      refine ⟨1, Pr.piT u, hpiG P, ?_⟩
      rw [map_one]
      exact mul_inv_cancel₀ h0
    rw [LinearMap.add_comp, LinearMap.comp_add]
    refine fourierTwist_add_integral sel mu cst hcst P (hvG P) _ _ _ ?_ ?_ ?_
    · intro i
      have hv := (htil P _ (hz'' P.1 (hSr P) _ (hF P _ (hsg P i)))).2
      have e : ((((Pr.piT u : 𝓞 X.E) : X.E)⁻¹ • atNL X.E (R.N R.m) (R.N R.m - 1)) ∘ₗ
          (((cBof sel mu cst u : ℕ) : X.E) • z') ∘ₗ (frsF sel mu p P).toLinearMap) (Pi.single i 1) =
          ((Pr.piT u : 𝓞 X.E) : X.E)⁻¹ * (((cBof sel mu cst u : ℕ) : X.E) *
            atNL X.E (R.N R.m) (R.N R.m - 1) (z' (frsF sel mu p P (Pi.single i 1)))) := by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, map_smul, smul_eq_mul] <;> ring
      rw [e]
      exact IntAt.mul hpiI (IntAt.mul (intAt_natCast_kernel_local_factors _ _) hv)
    · have hv := (htil P _ (hz'' P.1 (hSr P) _ hqr)).2
      rw [map_smul, map_smul, smul_eq_mul] at hv
      obtain ⟨m, hm⟩ := hqdvd P
      have e : ((((Pr.piT u : 𝓞 X.E) : X.E)⁻¹ • atNL X.E (R.N R.m) (R.N R.m - 1)) ∘ₗ
          (((cBof sel mu cst u : ℕ) : X.E) • z') ∘ₗ (frsF sel mu p P).toLinearMap) ((frsF sel mu p P).symm (repY Y)) =
          ((Pr.piT u : 𝓞 X.E) : X.E)⁻¹ * (((cBof sel mu cst u : ℕ) : X.E) *
            atNL X.E (R.N R.m) (R.N R.m - 1) (z' (repY Y))) := by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
          map_smul, smul_eq_mul] <;> ring
      rw [e, hm, Nat.cast_mul]
      have e3 : ((Col.qOf P.1 : ℕ) : X.E) * (m : X.E) * atNL X.E (R.N R.m) (R.N R.m - 1) (z' (repY Y)) =
          (m : X.E) * (((Col.qOf P.1 : ℕ) : X.E) * atNL X.E (R.N R.m) (R.N R.m - 1) (z' (repY Y))) := by ring
      rw [e3]
      exact IntAt.mul hpiI (IntAt.mul (intAt_natCast_kernel_local_factors _ _) hv)
    · rw [← LinearEquiv.map_smul]
      exact hFs P _ hqr
  unfold XiCpl2
  rw [hA]
  congr 1
  refine Finset.prod_congr rfl (fun P _ => ?_)
  rw [hPhi P, hft P]
end Formalism.L2.Ker
