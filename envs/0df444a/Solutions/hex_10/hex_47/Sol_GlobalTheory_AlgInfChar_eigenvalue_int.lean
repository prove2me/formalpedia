-- Prove2me | solution 1 for GlobalTheory.AlgInfChar.eigenvalue_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:18:20.005195+00:00
-- url     : https://prove2.me/submissions/a7dea155-1b46-4bdc-9ff8-8c39626ef534

import Mathlib
import Definitions.hex_b4.hex_8e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__WignerVanishingGL_a065ac49061e0780
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
import Theorems.hex_ef.hex_be.Thm_GlobalTheory_AlgInfChar_exists_joint_eigenvector
import Theorems.hex_ae.hex_87.Thm_GlobalTheory_AlgInfChar_expDiag_add
import Theorems.hex_27.hex_4e.Thm_GlobalTheory_AlgInfChar_expDiag_zero
import Theorems.hex_29.hex_44.Thm_GlobalTheory_AlgInfChar_hasDerivAt_expDiag
import Theorems.hex_7f.hex_52.Thm_GlobalTheory_AlgInfChar_reg_torus
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b7.hex_36.Thm_GlobalTheory_CuspRep_atEmb_eq
import Theorems.hex_26.hex_54.Thm_GlobalTheory_CuspRep_hasDerivAt_curve
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_d1.hex_49.Thm_GlobalTheory_GKCoh_AlgRep_hasDerivAt_curve
import Theorems.hex_ef.hex_a5.Thm_GlobalTheory_GKCoh_AlgRep_mat_mul_dmat
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
noncomputable section
open NumberField Matrix Topology GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL
open GlobalTheory GlobalTheory.AlgInfChar
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.AlgInfChar
theorem _root_.solution (Ξ : AlgRep E a) (τ : E →+* ℂ) (k : Fin a) (v : Fin Ξ.d → ℂ) (c : ℂ) (hv : v ≠ 0)
    (h : dualE Ξ τ k k *ᵥ v = c • v) : ∃ n : ℤ, c = (n : ℂ) := by
  have hadd : ∀ z z', torus τ k (z + z') = torus τ k z * torus τ k z' := fun z z' => by
    rw [torus, torus, torus, ← expDiag_add, ← Pi.single_add, atEmb_eq τ (z + z'), atEmb_eq τ z, atEmb_eq τ z']
    congr 2
    simp only [Complex.add_re, Complex.add_im, add_smul]; abel
  have hsm : ∀ (t : ℝ) z, torus τ k (t * z) = expDiag (t • Pi.single k (atEmb τ z)) := fun t z => by
    rw [torus, ← Pi.single_smul, atEmb_eq, atEmb_eq τ z]; simp [smul_smul]
  have h0 : torus τ k 0 = 1 := by simpa [expDiag_zero] using hsm 0 0
  have hS : ∀ z x, Commute (Ξ.mat (torus τ k z))ᵀ (dualS Ξ k k x) := fun z x => by
    have h1 := Ξ.mat_mul_dmat (torus τ k z) (Matrix.single k k x)
    have h2 : (torus τ k z).val * Matrix.single k k x = Matrix.single k k x * (torus τ k z).val := by
      rw [← Matrix.diagonal_single]; exact Matrix.commute_diagonal _ _
    rw [h2, Units.mul_inv_cancel_right] at h1
    refine Commute.neg_right ?_
    exact (Matrix.transpose_mul _ _).symm.trans ((congrArg Matrix.transpose h1).symm.trans (Matrix.transpose_mul _ _))
  obtain ⟨u, hu, hu0, χ, hχ⟩ := exists_joint_eigenvector (fun z : ℂ => Matrix.toLin' (Ξ.mat (torus τ k z))ᵀ)
    (fun z z' => by
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul,
        ← Matrix.transpose_mul, ← Matrix.transpose_mul, ← map_mul, ← map_mul, ← hadd, ← hadd, add_comm])
    (Module.End.eigenspace (Matrix.toLin' (dualE Ξ τ k k)) c)
    ((Submodule.ne_bot_iff _).2 ⟨v, Module.End.mem_eigenspace_iff.2 h, hv⟩)
    (fun z u hu => by
      have h1 : Commute (Ξ.mat (torus τ k z))ᵀ (dualE Ξ τ k k) :=
        ((hS z _).sub_right ((hS z _).smul_right _)).smul_right _
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hu ⊢
      rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← h1.eq, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul])
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hu
  simp only [Matrix.toLin'_apply] at hχ
  let ψ : Multiplicative ℂ →* ℂ :=
    { toFun := fun z => χ z.toAdd
      map_one' := smul_left_injective ℂ hu0 (by simpa [h0] using (hχ 0).symm)
      map_mul' := fun z z' => smul_left_injective ℂ hu0 (by
        simp only [toAdd_mul]
        rw [← hχ, hadd, map_mul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hχ, Matrix.mulVec_smul, hχ, smul_smul]) }
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu0
  have hi' : u i ≠ 0 := hi
  have hc : ∀ z, χ z * u i = ∑ j, Ξ.mat (torus τ k z) j i * u j := fun z => (congrFun (hχ z) i).symm
  have hψ : (ψ : Multiplicative ℂ → ℂ) ∈ laurent := by
    convert laurent.sum_mem (t := Finset.univ) fun j _ => laurent.smul_mem (u j / u i) (reg_torus τ k (Ξ.reg j i)) using 1
    funext z
    change χ z.toAdd = _
    rw [← mul_left_inj' hi', hc, Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  obtain ⟨p, hp⟩ : ψ ∈ Set.range expChar := by
    by_contra hn
    exact (linearIndependent_monoidHom (Multiplicative ℂ) ℂ).notMem_span_image hn hψ
  have key : ∀ z, (dualS Ξ k k (atEmb τ z) *ᵥ u) i = -(p.1 * z + p.2 * starRingEnd ℂ z) * u i := by
    intro z
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (Ξ.hasDerivAt_curve _ _ (by simp [expDiag_zero])
      (hasDerivAt_expDiag (Pi.single k (atEmb τ z))) j i).mul_const (u j)
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (t * (p.1 * z + p.2 * starRingEnd ℂ z)) * u i)
        ((p.1 * z + p.2 * starRingEnd ℂ z) * u i) 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const
        (p.1 * z + p.2 * starRingEnd ℂ z)).cexp.mul_const (u i)
    have h3 := h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      have e : χ (t * z) = _ := (DFunLike.congr_fun hp (Multiplicative.ofAdd (t * z))).symm
      simp only [← hsm, ← hc, e, expChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, map_mul, Complex.conj_ofReal]
      congr 2; ring))
    rw [neg_mul, ← h3, dualS, Matrix.neg_mulVec, Matrix.diagonal_single]
    rfl
  refine ⟨-p.1, mul_right_cancel₀ hi' ?_⟩
  have h1 := congrFun hu i
  simp only [dualE, Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.smul_apply, Pi.sub_apply, key, smul_eq_mul, map_one,
    Complex.conj_I] at h1
  push_cast
  linear_combination -h1 + ((p.1 - p.2) / 2 * u i) * Complex.I_mul_I
end GlobalTheory.AlgInfChar
